// PDF 表示（PDF.js）。閲覧専用
import * as pdfjsLib from "pdfjs-dist/legacy/build/pdf.mjs";
globalThis.pdfjsLib = pdfjsLib;
const { EventBus, PDFLinkService, PDFFindController, PDFViewer } = await import("pdfjs-dist/legacy/web/pdf_viewer.mjs");
const at = p => new URL(p, document.baseURI).href;
pdfjsLib.GlobalWorkerOptions.workerSrc = at("pdf.worker.mjs");

export class Pane {
  constructor(root, onpage, onfind, onopen) { this.root = root; this.onpage = onpage; this.onfind = onfind; this.onopen = onopen; }
  async open(data, pos) {
    this.close();
    const box = document.createElement("div"), inner = document.createElement("div");
    box.className = "scroll"; box.tabIndex = 0; inner.className = "pdfViewer"; box.append(inner); this.root.append(box);
    const bus = new EventBus(), links = new PDFLinkService({ eventBus: bus, externalLinkTarget: 2, externalLinkRel: "noopener noreferrer" });
    const viewer = new PDFViewer({ container: box, viewer: inner, eventBus: bus, linkService: links, findController: new PDFFindController({ eventBus: bus, linkService: links }), annotationEditorMode: -1, annotationMode: 1, removePageBorders: true });
    links.setViewer(viewer);
    bus.on("annotationlayerrendered", async e => { // 原文などの開閉ボタンに印を付ける（押せる範囲を広げるため）
      for (const a of await e.source.pdfPage.getAnnotations()) if (a.setOCGState) e.source.div.querySelector(`.annotationLayer [data-annotation-id="${a.id}"]`)?.classList.add("toggle");
    });
    const task = pdfjsLib.getDocument({ data, cMapUrl: at("cmaps/"), cMapPacked: true, standardFontDataUrl: at("standard_fonts/"), wasmUrl: at("wasm/"), iccUrl: at("iccs/"), enableXfa: false });
    const me = this.cur = { box, inner, bus, eventBus: bus, viewer, task };
    const doc = await task.promise;
    if (this.cur !== me) return;
    me.doc = doc;
    const ready = new Promise(r => bus.on("pagesinit", r, { once: true }));
    viewer.setDocument(doc); links.setDocument(doc);
    await ready;
    if (this.cur !== me) return;
    viewer.currentScaleValue = pos?.scale || "page-width";
    if (pos?.page) { await viewer.pagesPromise; if (this.cur !== me) return; this.#restore(pos); }
    me.ready = true; this.onopen(me);
    const tell = () => { if (this.cur === me) this.onpage(viewer.currentPageNumber, doc.numPages); };
    bus.on("pagechanging", tell); box.addEventListener("scroll", tell, { passive: true }); tell();
    const found = e => { if (this.cur === me) this.onfind(e.matchesCount, e.state); };
    bus.on("updatefindcontrolstate", found); bus.on("updatefindmatchescount", found);
    this.#pinch(me);
    box.addEventListener("click", e => { // ボタンが密集している所では、指にいちばん近いものを開閉する
      const hit = e.isTrusted && e.detail && e.target.closest?.(".toggle"); if (!hit) return;
      const gap = t => { const r = t.getBoundingClientRect(); return Math.abs(e.clientY - (r.top + r.bottom) / 2); };
      const near = [...hit.parentElement.querySelectorAll(".toggle")].reduce((p, t) => gap(t) < gap(p) ? t : p, hit);
      if (near !== hit) { e.preventDefault(); e.stopPropagation(); near.querySelector("a").click(); }
    }, true);
    let w = box.clientWidth;
    me.ro = new ResizeObserver(() => { // 端末を回転したとき
      if (box.clientWidth === w || !box.clientWidth) return;
      w = box.clientWidth;
      if (isNaN(viewer.currentScaleValue)) { const p = this.position(); viewer.currentScaleValue = viewer.currentScaleValue; this.#restore(p); }
    });
    me.ro.observe(box);
  }
  close() { const c = this.cur; this.cur = null; if (!c) return; c.ro?.disconnect(); c.viewer.setDocument(null); c.task.destroy(); c.box.remove(); }
  position() {
    const c = this.cur; if (!c?.ready) return null;
    const n = c.viewer.currentPageNumber, d = c.viewer.getPageView(n - 1).div;
    return { page: n, frac: (c.box.scrollTop - d.offsetTop) / d.offsetHeight, left: c.box.scrollLeft / c.box.scrollWidth, scale: c.viewer.currentScaleValue };
  }
  #restore(p) {
    const { viewer, box } = this.cur, n = Math.min(Math.max(1, p.page), viewer.pagesCount), d = viewer.getPageView(n - 1).div;
    box.scrollTop = d.offsetTop + p.frac * d.offsetHeight; box.scrollLeft = p.left * box.scrollWidth;
  }
  goto(n) { if (this.cur?.ready) this.cur.viewer.currentPageNumber = n; }
  zoom(f) { const c = this.cur; if (c?.ready) { const r = c.box.getBoundingClientRect(); this.#scale(c, f, r.left + r.width / 2, r.top + r.height / 2); } }
  fit() { if (this.cur?.ready) this.cur.viewer.currentScaleValue = "page-width"; }
  #scale(c, f, x, y) {
    const s = c.viewer.currentScale; f = Math.min(6, Math.max(.25, s * f)) / s;
    c.viewer.updateScale({ scaleFactor: f, origin: [x, y], drawingDelay: 200 });
  }
  find(query, again, back) { this.cur?.bus.dispatch("find", { source: this, type: again ? "again" : "", query, caseSensitive: false, entireWord: false, highlightAll: true, findPrevious: !!back, matchDiacritics: false }); }
  endFind() { this.cur?.bus.dispatch("findbarclose", { source: this }); }
  #pinch(c) { // 2本指の拡大縮小。指を動かす間は見た目だけ変え、離したら描き直す
    let g = null;
    const d = t => Math.hypot(t[0].clientX - t[1].clientX, t[0].clientY - t[1].clientY);
    c.box.addEventListener("touchstart", e => {
      if (e.touches.length !== 2) return;
      e.preventDefault();
      const t = e.touches, x = (t[0].clientX + t[1].clientX) / 2, y = (t[0].clientY + t[1].clientY) / 2, r = c.inner.getBoundingClientRect();
      g = { d: d(t) || 1, x, y, f: 1 };
      c.inner.style.transformOrigin = `${x - r.left}px ${y - r.top}px`;
    }, { passive: false });
    c.box.addEventListener("touchmove", e => {
      if (!g || e.touches.length !== 2) return;
      e.preventDefault(); g.f = d(e.touches) / g.d; c.inner.style.transform = `scale(${g.f})`;
    }, { passive: false });
    const end = () => { if (!g) return; const k = g; g = null; c.inner.style.transform = ""; if (Math.abs(k.f - 1) > .02) this.#scale(c, k.f, k.x, k.y); };
    c.box.addEventListener("touchend", end); c.box.addEventListener("touchcancel", end);
  }
}
