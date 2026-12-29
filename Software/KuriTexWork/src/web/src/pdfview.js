// PDF 表示（PDF.js）。再組版後は裏で描画を終えてから入れ替え、閲覧位置とちらつきを抑える
import "./pdfglobal.js";
import * as pdfjsLib from "pdfjs-dist/legacy/build/pdf.mjs";
import { EventBus, PDFLinkService, PDFFindController, PDFViewer, FindState } from "pdfjs-dist/legacy/web/pdf_viewer.mjs";

pdfjsLib.GlobalWorkerOptions.workerSrc = chrome.runtime.getURL("pdf.worker.mjs");
const url = p => chrome.runtime.getURL(p);

export class PdfPane {
  constructor(root, handlers) {
    this.root = root; this.on = handlers; this.cur = null;
    this.view = { scale: "page-width", rotation: 0, page: 1, frac: 0, left: 0 };
    this.query = null;
    root.addEventListener("wheel", e => { // Ctrl＋ホイールで PDF だけを拡大縮小
      if (!e.ctrlKey) return;
      e.preventDefault();
      if (this.cur && e.deltaY) this.zoom(e.deltaY < 0 ? 1.1 : 1 / 1.1, e);
    }, { passive: false });
    let w = 0;
    new ResizeObserver(() => {
      if (!this.cur || root.clientWidth === w || !root.clientWidth) return;
      w = root.clientWidth;
      if (isNaN(this.view.scale)) { const p = this.position(); this.cur.viewer.currentScaleValue = this.view.scale; this.#scroll(this.cur, p); }
    }).observe(root);
  }

  async show(data, gen) {
    const old = this.cur;
    if (old) Object.assign(this.view, this.position());
    const box = document.createElement("div"), inner = document.createElement("div");
    box.className = "pdf-scroll waiting"; box.tabIndex = 0; inner.className = "pdfViewer";
    box.append(inner); this.root.append(box);
    const eventBus = new EventBus();
    const links = new PDFLinkService({ eventBus, externalLinkTarget: 2, externalLinkRel: "noopener noreferrer" });
    const finder = new PDFFindController({ eventBus, linkService: links, updateMatchesCountOnProgress: true });
    const viewer = new PDFViewer({ container: box, viewer: inner, eventBus, linkService: links, findController: finder, annotationEditorMode: -1, annotationMode: 1, removePageBorders: false });
    links.setViewer(viewer);
    const task = pdfjsLib.getDocument({
      data, cMapUrl: url("cmaps/"), cMapPacked: true, standardFontDataUrl: url("standard_fonts/"), wasmUrl: url("wasm/"), iccUrl: url("iccs/"),
      isEvalSupported: false, enableXfa: false,
    });
    const me = { gen, box, viewer, eventBus, finder, task, links };
    let doc;
    try { doc = await task.promise; } catch (e) { box.remove(); throw e; }
    me.doc = doc;
    await new Promise(ok => { eventBus.on("pagesinit", ok, { once: true }); viewer.setDocument(doc); links.setDocument(doc, null); });
    if (this.view.rotation) viewer.pagesRotation = this.view.rotation;
    viewer.currentScaleValue = this.view.scale;
    this.#scroll(me, this.view);
    // 表示中のページを描き終えるまで旧版を見せておく
    await new Promise(ok => {
      const want = Math.min(this.view.page, doc.numPages);
      eventBus.on("pagerendered", e => { if (Math.abs(e.pageNumber - want) <= 1) ok(); });
      setTimeout(ok, old ? 4000 : 800);
    });
    if (old && this.cur === old) { // 待つ間のスクロール・拡大を引き継ぐ
      const p = this.position();
      if (viewer.currentScaleValue !== String(this.view.scale)) viewer.currentScaleValue = this.view.scale;
      if (p.page !== this.view.page || p.frac !== this.view.frac) this.#scroll(me, p);
      Object.assign(this.view, p);
    }
    this.cur = me;
    box.classList.remove("waiting");
    if (old) { old.viewer.setDocument(null); old.box.remove(); old.task.destroy(); }
    box.addEventListener("click", e => {
      if (!(e.ctrlKey || e.metaKey) || e.button) return;
      e.preventDefault(); e.stopPropagation(); // PDF 内リンクより SyncTeX を優先
      const hit = this.#hit(e);
      if (hit) this.on.onJump(hit);
    }, true);
    const moved = () => { if (this.cur === me) { Object.assign(this.view, this.position()); this.on.onMove(); } };
    box.addEventListener("scroll", moved, { passive: true });
    eventBus.on("scalechanging", () => { if (this.cur === me) this.on.onMove(); });
    eventBus.on("updatefindcontrolstate", e => this.on.onFind(e.state, e.matchesCount));
    eventBus.on("updatefindmatchescount", e => this.on.onFind(null, e.matchesCount));
    // 大きさの異なるページが混じる場合は、全ページの寸法が確定してから位置を合わせ直す
    viewer.pagesPromise?.then(() => {
      if (this.cur === me && doc.numPages > 1 && new Set([...Array(doc.numPages).keys()].map(i => { const v = viewer.getPageView(i).viewport; return v.width.toFixed() + "x" + v.height.toFixed(); })).size > 1) this.#scroll(me, this.view);
    });
    if (this.query) this.find(this.query.text, this.query);
    this.on.onShow(me);
    moved();
  }

  get pages() { return this.cur?.doc.numPages || 0; }
  get gen() { return this.cur?.gen || ""; }
  get percent() { return this.cur ? Math.round(this.cur.viewer.currentScale * 100) : 100; }

  #page(me, n) { return me.viewer.getPageView(n - 1)?.div; }

  /** 画面最上段のページと、そのページ内の位置（ページ高さに対する割合） */
  position() {
    const { box, viewer } = this.cur, top = box.getBoundingClientRect().top + 1;
    let lo = 1, hi = this.pages; // 下端が画面上端より下にある最初のページ
    while (lo < hi) { const m = (lo + hi) >> 1; if (viewer.getPageView(m - 1).div.getBoundingClientRect().bottom > top) hi = m; else lo = m + 1; }
    const r = viewer.getPageView(lo - 1).div.getBoundingClientRect();
    return { page: lo, frac: (top - 1 - r.top) / r.height, left: box.scrollLeft };
  }
  #scroll(me, { page, frac, left }) {
    const d = this.#page(me, Math.max(1, Math.min(page, me.doc.numPages)));
    if (!d) return;
    const r = d.getBoundingClientRect(), b = me.box.getBoundingClientRect();
    me.box.scrollTop += r.top - b.top + r.height * (frac || 0);
    me.box.scrollLeft = left || 0;
  }
  goto(page) { if (this.cur) this.#scroll(this.cur, { page, frac: 0, left: this.cur.box.scrollLeft }); }

  setScale(v) { this.view.scale = v; if (!this.cur) return; const p = this.position(); this.cur.viewer.currentScaleValue = v; this.#scroll(this.cur, p); this.on.onMove(); }
  zoom(f, at) {
    if (!this.cur) return;
    const { box, viewer } = this.cur, b = box.getBoundingClientRect();
    const x = at ? at.clientX : b.left + b.width / 2, y = at ? at.clientY : b.top + b.height / 3;
    const p = this.#under(x, y);
    const s = Math.min(5, Math.max(0.25, viewer.currentScale * f));
    this.view.scale = String(Math.round(s * 1000) / 1000);
    viewer.currentScaleValue = this.view.scale;
    if (p) { const r = p.div.getBoundingClientRect(); box.scrollTop += r.top + r.height * p.fy - y; box.scrollLeft += r.left + r.width * p.fx - x; }
    this.on.onMove();
  }
  #under(x, y) {
    for (const el of this.cur.box.querySelectorAll(".page")) {
      const r = el.getBoundingClientRect();
      if (y >= r.top - 8 && y <= r.bottom + 8) return { div: el, fx: (x - r.left) / r.width, fy: (y - r.top) / r.height };
    }
  }
  rotate(d) {
    if (!this.cur) return;
    const page = this.position().page;
    this.view.rotation = (this.view.rotation + d + 360) % 360;
    this.cur.viewer.pagesRotation = this.view.rotation;
    this.#scroll(this.cur, { page, frac: 0, left: 0 });
    this.on.onMove();
  }

  find(text, { caseSensitive = false, prev = false, again = false } = {}) {
    this.query = text ? { text, caseSensitive } : null;
    this.cur?.eventBus.dispatch(text ? "find" : "findbarclose", { source: this, type: again ? "again" : "", query: text, caseSensitive, entireWord: false, highlightAll: true, findPrevious: prev, matchDiacritics: true });
  }

  /** 画面上の点 → SyncTeX 座標（ページ左上原点、bp）。ズーム・回転・余白は viewport 変換が吸収する */
  #hit(e) {
    const div = e.target.closest?.(".page");
    if (!div) return null;
    const n = +div.dataset.pageNumber, vp = this.cur.viewer.getPageView(n - 1).viewport;
    const r = div.getBoundingClientRect(), w = r.width - 2 * div.clientLeft, h = r.height - 2 * div.clientTop;
    const [px, py] = vp.convertToPdfPoint((e.clientX - r.left - div.clientLeft) * vp.width / w, (e.clientY - r.top - div.clientTop) * vp.height / h);
    const [x0, , , y1] = vp.viewBox;
    return { page: n, x: px - x0, y: y1 - py, context: textAround(div, e) };
  }

  /** SyncTeX の範囲へ移動して強調する。near: 原稿側の前後の文字 */
  async reveal(boxes, near) {
    const me = this.cur;
    if (!me || !boxes.length) return false;
    let main = -1;
    if (near && boxes.length > 1) main = await this.#refine(me, boxes, near);
    const target = boxes[Math.max(0, main)];
    const place = (b, cls) => {
      const div = this.#page(me, b.page);
      if (!div) return null;
      const vp = me.viewer.getPageView(b.page - 1).viewport, [x0, , , y1] = vp.viewBox;
      const [a, b1] = vp.convertToViewportPoint(x0 + b.x, y1 - b.y), [c, d] = vp.convertToViewportPoint(x0 + b.x + b.w, y1 - b.y - b.h);
      const el = document.createElement("div"), pc = (v, t) => (100 * v / t) + "%";
      el.className = "sync-box " + cls;
      Object.assign(el.style, { left: pc(Math.min(a, c), vp.width), top: pc(Math.min(b1, d), vp.height), width: pc(Math.abs(c - a), vp.width), height: pc(Math.abs(d - b1), vp.height) });
      div.append(el);
      return el;
    };
    const first = place(target, "");
    if (!first) return false;
    const r = first.getBoundingClientRect(), v = me.box.getBoundingClientRect();
    if (r.top < v.top + 30 || r.bottom > v.bottom - 30) me.box.scrollTop += r.top - v.top - v.height / 3;
    if (r.left < v.left || (r.right > v.right && r.width < v.width)) me.box.scrollLeft += r.left - v.left - 20;
    const marks = [first, ...boxes.filter(b => b !== target).map(b => place(b, main < 0 && b.page === target.page ? "" : "weak"))];
    clearTimeout(this.flashTimer); this.marks?.forEach(m => m?.remove());
    this.marks = marks;
    this.flashTimer = setTimeout(() => marks.forEach(m => m?.remove()), 1800);
    return true;
  }

  // 1つの長い段落は複数行に対応するため、SyncTeX の範囲内に限って、前後の文字から行を絞る
  async #refine(me, boxes, near) {
    const chars = [];
    for (const p of [...new Set(boxes.map(b => b.page))].slice(0, 4)) {
      const page = await me.doc.getPage(p), tc = await page.getTextContent(), [x0, , , y1] = page.view;
      for (const it of tc.items) {
        if (!it.str?.trim()) continue;
        const x = it.transform[4] - x0, y = y1 - it.transform[5];
        const i = boxes.findIndex(b => b.page === p && x + it.width >= b.x - 2 && x <= b.x + b.w + 2 && y >= b.y - 1 && y <= b.y + b.h + 1);
        if (i >= 0) for (const c of it.str.replace(/\s/g, "")) chars.push([c, i]);
      }
    }
    const at = locate(near, chars.map(c => c[0]).join(""));
    return at < 0 ? -1 : [...chars][codeIndex(chars, at)][1];
  }
}

const codeIndex = (chars, at) => { let n = 0; for (let i = 0; i < chars.length; i++) { if (n >= at) return i; n += chars[i][0].length; } return chars.length - 1; };

/** ctx={text,at}: text の at 番目の文字を含む部分文字列が、hay の中で一意に見つかる位置を返す（空白は除いて渡す） */
export function locate({ text, at }, hay) {
  for (let len = Math.min(16, text.length); len >= 3; len--)
    for (let k = 0; k < len; k++) {
      const s = at - (len >> 1) + (k & 1 ? -((k + 1) >> 1) : k >> 1);
      if (s < 0 || s + len > text.length || at < s || at >= s + len) continue;
      const i = hay.indexOf(text.slice(s, s + len));
      if (i >= 0 && hay.indexOf(text.slice(s, s + len), i + 1) < 0) return i + at - s;
    }
  return -1;
}

function textAround(pageDiv, e) {
  const layer = pageDiv.querySelector(".textLayer"), c = document.caretPositionFromPoint?.(e.clientX, e.clientY);
  if (!layer || !c || c.offsetNode.nodeType !== 3 || !layer.contains(c.offsetNode)) return null;
  const r = c.offsetNode.parentElement.getBoundingClientRect();
  if (e.clientY < r.top - 4 || e.clientY > r.bottom + 4) return null;
  const w = document.createTreeWalker(layer, NodeFilter.SHOW_TEXT), nodes = [];
  let i = -1;
  while (w.nextNode()) { if (w.currentNode === c.offsetNode) i = nodes.length; nodes.push(w.currentNode.data); }
  if (i < 0) return null;
  const strip = s => s.replace(/\s/g, "");
  const before = strip(nodes.slice(Math.max(0, i - 40), i).join("") + nodes[i].slice(0, c.offset)), after = strip(nodes[i].slice(c.offset) + nodes.slice(i + 1, i + 40).join(""));
  const b = before.slice(-24), text = b + after.slice(0, 24);
  return text ? { text, at: Math.min(b.length, text.length - 1) } : null;
}
export { FindState };
