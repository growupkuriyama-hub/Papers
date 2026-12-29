// コメントの画面（PDF 上の印、一覧、入力欄）。スマホ版と PC 版で共通
import * as M from "./notes-model.js";
const el = (tag, props = {}, ...kids) => { const e = Object.assign(document.createElement(tag), props); e.append(...kids); return e; };
const btn = (label, onclick, props = {}) => el("button", { type: "button", onclick, ...props }, label);
const day = t => { const d = new Date(t); return isNaN(d) ? "" : d.toLocaleString("ja-JP", { year: d.getFullYear() === new Date().getFullYear() ? undefined : "numeric", month: "numeric", day: "numeric", hour: "numeric", minute: "2-digit" }); };
const memo = { get(k) { try { return JSON.parse(localStorage.getItem(k)); } catch { return null; } }, set(k, v) { try { v ? localStorage.setItem(k, JSON.stringify(v)) : localStorage.removeItem(k); } catch { } } };

/** ページの文字を空白なしでつなぎ、各文字がどの文字列の何文字目かを覚える */
function pack(layer) {
  const w = document.createTreeWalker(layer, NodeFilter.SHOW_TEXT), at = []; let s = "";
  while (w.nextNode()) { const n = w.currentNode, t = n.data; for (let i = 0; i < t.length; i++) if (!/\s/.test(t[i])) { s += t[i]; at.push([n, i]); } }
  return { s, at };
}

export class Notes {
  /** store: list(work)・put(doc)・sync(auto)。opt: by（"スマホ"/"PC"）・onCount・onToggle(開いているか)・popAt（選択のそばにボタンを出す） */
  constructor(panel, store, opt) {
    this.panel = panel; this.store = store; this.opt = opt; this.docs = []; this.where = new Map(); this.work = ""; this.me = null; this.compose = null; this.status = ""; this.showDone = false; this.turn = 0;
    this.pop = btn("💬 コメント", () => { const a = this.picked; this.hidePop(); getSelection().removeAllRanges(); if (a) this.write({ type: "new", anchor: a }); }, { id: "note-pop", hidden: true, onpointerdown: e => e.preventDefault() });
    document.body.append(this.pop);
    let timer; document.addEventListener("selectionchange", () => { clearTimeout(timer); timer = setTimeout(() => this.#picked(), 250); });
    this.list = el("div", { className: "note-list" }); this.state = el("div", { className: "note-state" }); this.state.setAttribute("role", "status");
    this.head = el("b");
    panel.append(el("div", { className: "note-head" }, this.head, btn("同期", () => this.sync(false), { className: "note-sync", title: "GitHub とコメントを同期します" }), btn("×", () => this.toggle(false), { className: "note-close", title: "閉じる", ariaLabel: "コメントを閉じる" })),
      this.state, el("div", { className: "note-new" }, btn("このページに書く", () => this.write({ type: "new", anchor: { kind: "page", page: this.#page() } }), { className: "note-page" }), btn("作品全体に書く", () => this.write({ type: "new", anchor: { kind: "work" } }), { className: "note-work" })), this.list);
  }
  get isOpen() { return !this.panel.hidden; }
  #page() { return this.me?.viewer.currentPageNumber || 1; }
  #live() { return this.docs.filter(d => !d.deleted.v); }

  async open(work) {
    this.work = work; this.docs = []; this.where.clear(); this.compose = null; this.status = ""; this.hidePop();
    if (!work) return;
    const d = memo.get("ktw-note-draft-" + work); // 書きかけは、アプリが閉じられても残す
    if (d?.text && d.compose) this.compose = d.compose;
    await this.reload(); this.sync(true);
  }
  async reload() {
    const work = this.work; if (!work) return;
    const docs = await this.store.list(work);
    if (work !== this.work) return;
    this.docs = docs.flatMap(d => { try { return [M.normal(d)]; } catch { return []; } });
    if (this.compose && this.compose.type !== "new" && !this.#live().some(d => d.id === this.compose.id)) this.compose = { type: "new", anchor: { kind: "page", page: this.#page() } };
    this.render(); await this.#locate();
  }
  /** auto: 画面を開いたときなどの自動同期。失敗しても一覧に理由を出すだけ */
  async sync(auto) {
    const work = this.work; if (!work) return;
    this.#say("同期しています…");
    let text;
    try { text = await this.store.sync(auto) || "同期済み " + day(Date.now()); } catch (e) { text = "この端末に保存済みです。まだ同期できていません: " + e.message.split("\n")[0]; }
    if (work !== this.work) return;
    this.#say(text); await this.reload();
  }
  #say(t) { this.status = t; this.state.replaceChildren(t, ...(this.opt.extra?.() || [])); }

  toggle(on = !this.isOpen, quiet = false) {
    if (on === this.isOpen) return;
    this.panel.hidden = !on; if (!quiet) this.opt.onToggle?.(on);
    if (on) { this.render(true); if (this.compose) this.box?.focus(); }
  }
  write(c) {
    if (this.compose && this.box?.value.trim() && JSON.stringify(c) !== JSON.stringify(this.compose)) { this.toggle(true); this.box.focus(); return this.#say("書きかけのコメントがあります。先に保存するか、やめるを押してください。"); }
    this.compose = c; this.toggle(true); this.render(true); this.box.focus(); this.box.scrollIntoView({ block: "nearest" });
  }
  #finish() { memo.set("ktw-note-draft-" + this.work, null); this.compose = this.box = null; this.render(true); }
  async #save() {
    const text = this.box.value.trim(), c = this.compose, work = this.work, d = this.docs.find(x => x.id === c.id);
    if (!text) return this.box.focus();
    const doc = c.type === "new" ? M.create(work, c.anchor, text, this.opt.by) : c.type === "reply" ? M.reply(d, text, this.opt.by) : M.edit(d, c.post, text);
    if (await this.#put(doc)) this.#finish();
  }
  async #put(doc) { // まずこの端末に書き、それから同期する
    try { const r = M.normal(await this.store.put(doc)); this.docs = [...this.docs.filter(d => d.id !== r.id), r]; }
    catch (e) { this.#say("保存できませんでした: " + e.message); return false; }
    this.render(); this.#locate(); this.sync(true); return true;
  }

  #composer() {
    const old = memo.get("ktw-note-draft-" + this.work), c = this.compose, mine = old && JSON.stringify(old.compose) === JSON.stringify(c);
    const now = c.type === "edit" ? M.textOf(this.docs.find(d => d.id === c.id).posts.find(p => p.id === c.post)) : "";
    this.box = el("textarea", { rows: 4, value: mine ? old.text : now, placeholder: c.type === "reply" ? "返信を書く" : "思いついたことを書く", ariaLabel: "コメント" });
    this.box.oninput = () => memo.set("ktw-note-draft-" + this.work, { compose: c, text: this.box.value });
    this.box.onkeydown = e => { if (e.key === "Enter" && (e.ctrlKey || e.metaKey) && !e.isComposing) { e.preventDefault(); e.stopPropagation(); this.#save(); } };
    const a = c.anchor;
    return el("div", { className: "note-write" }, ...(c.type === "new" ? [el("div", { className: "note-where" }, a.kind === "work" ? "作品全体" : a.page + "ページ"), ...(a.quote ? [el("blockquote", {}, M.cut(a.quote, 120))] : [])] : []),
      this.box, el("div", { className: "note-acts" }, btn("保存", () => this.#save(), { className: "note-save" }), btn("やめる", () => this.#finish(), { className: "note-cancel" })));
  }
  /** 入力中は一覧を作り直さない（変換中の文字や入力位置を壊さないため） */
  render(force = false) {
    const live = this.#live(), open = live.filter(d => !d.resolved.v), done = live.length - open.length;
    this.head.textContent = `コメント ${open.length}件`; this.opt.onCount?.(open.length);
    if (!force && this.compose && this.box?.isConnected) return;
    const key = d => { const w = this.where.get(d.id); return d.anchor.kind === "work" ? [0, 0] : d.anchor.kind === "page" ? [d.anchor.page, -1] : w ? [w.page, w.from] : w === null ? [1e9, d.anchor.page] : [d.anchor.page, d.anchor.y]; };
    const shown = (this.showDone ? live : open).map(d => [key(d), d]).sort(([a, x], [b, y]) => a[0] - b[0] || a[1] - b[1] || (x.posts[0].at < y.posts[0].at ? -1 : 1)).map(x => x[1]);
    const c = this.compose, top = this.list.scrollTop;
    if (c && c.type !== "new" && !shown.some(d => d.id === c.id)) shown.unshift(this.docs.find(d => d.id === c.id));
    this.list.replaceChildren(...(c?.type === "new" ? [this.#composer()] : []), ...shown.map(d => this.#item(d)),
      ...(!shown.length && !c ? [el("p", { className: "note-empty" }, "まだコメントはありません。PDF の文字を選ぶと、その場所に書けます。")] : []),
      ...(done ? [btn(this.showDone ? "解決済みを隠す" : `解決済みも表示（${done}件）`, () => { this.showDone = !this.showDone; this.render(true); }, { className: "note-done" })] : []));
    this.list.scrollTop = top;
  }
  #item(d) {
    const a = d.anchor, w = this.where.get(d.id), c = this.compose, lost = a.kind === "text" && w === null;
    const label = a.kind === "work" ? "作品全体" : lost ? `位置不明（元は${a.page}ページ）` : (w?.page || a.page) + "ページ" + (w?.part ? "（文章が変わっています）" : "");
    const erase = (p, f) => { // 2回押すと削除。途中で同期が終わって一覧を作り直しても、確認の状態を保つ
      const key = d.id + p.id, asked = this.asked === key;
      return btn(asked ? "本当に削除" : "削除", e => {
        if (this.asked === key) { this.asked = ""; return f(); }
        this.asked = key; e.currentTarget.textContent = "本当に削除";
        clearTimeout(this.askTimer); this.askTimer = setTimeout(() => { this.asked = ""; this.render(); }, 5000);
      });
    };
    const post = (p, i) => c?.type === "edit" && c.id === d.id && c.post === p.id ? this.#composer() : el("div", { className: i ? "note-post note-reply" : "note-post" },
      el("div", { className: "note-text" }, M.textOf(p)), el("div", { className: "note-meta" }, `${day(p.at)}　${p.by}${p.versions.length > 1 ? "　編集済み" : ""}`,
        btn("編集", () => this.write({ type: "edit", id: d.id, post: p.id })), erase(p, () => this.#put(i ? M.removePost(d, p.id) : M.setFlag(d, "deleted", true)))));
    const box = el("article", { className: "note-item" + (d.resolved.v ? " done" : "") },
      a.kind === "work" ? el("div", { className: "note-where" }, label) : btn(label, () => this.jump(d), { className: "note-where", title: "PDF のこの場所へ" }),
      ...(a.quote ? [el("blockquote", { onclick: () => this.jump(d) }, M.cut(a.quote, 120))] : []),
      ...d.posts.filter((p, i) => !i || !p.deleted.v).map(post),
      c?.type === "reply" && c.id === d.id ? this.#composer() : el("div", { className: "note-acts" }, btn("返信", () => this.write({ type: "reply", id: d.id })), btn(d.resolved.v ? "未解決に戻す" : "解決済みにする", () => this.#put(M.setFlag(d, "resolved", !d.resolved.v)))));
    box.dataset.id = d.id;
    return box;
  }
  focus(id) {
    const d = this.docs.find(x => x.id === id); if (d?.resolved.v) this.showDone = true;
    this.toggle(true); this.render();
    const e = this.list.querySelector(`[data-id="${id}"]`); if (!e) return;
    e.scrollIntoView({ block: "center" }); e.classList.add("flash"); setTimeout(() => e.classList.remove("flash"), 1600);
  }

  // ---------- PDF ----------
  /** me: { viewer, box, doc, eventBus }。PDF を開いた・入れ替えたときに呼ぶ */
  attach(me) {
    this.me = me; this.where.clear();
    for (const n of ["textlayerrendered", "pagerendered"]) me.eventBus.on(n, e => { if (this.me === me) this.#draw(e.pageNumber); });
    me.box.addEventListener("click", e => {
      if (this.me !== me || e.ctrlKey || e.metaKey || !getSelection().isCollapsed || e.target.closest("a, .toggle")) return;
      const hit = [...e.target.closest(".page")?.querySelectorAll(".note-mark") || []].find(m => { const r = m.getBoundingClientRect(); return e.clientX >= r.left - 3 && e.clientX <= r.right + 3 && e.clientY >= r.top - 3 && e.clientY <= r.bottom + 3; });
      if (hit) this.focus(hit.dataset.id);
    });
    this.#locate();
  }
  detach() { this.me = null; this.hidePop(); }
  async #locate() { // 各コメントの今の場所を求める
    const me = this.me, turn = ++this.turn; if (!me) return;
    me.noteText ||= new Map();
    const text = n => { let t = me.noteText.get(n); if (!t) me.noteText.set(n, t = me.doc.getPage(n).then(p => p.getTextContent()).then(c => M.strip(c.items.map(i => i.str || "").join("")))); return t; };
    try {
      for (const d of this.#live()) {
        if (d.anchor.kind !== "text" || this.where.has(d.id)) continue;
        const w = await M.locateAnchor(d.anchor, me.doc.numPages, text);
        if (this.me !== me || turn !== this.turn) return;
        this.where.set(d.id, w);
      }
    } catch (e) { if (this.me === me) console.warn("notes", e); return; }
    this.render();
    for (let i = 1; i <= me.doc.numPages; i++) this.#draw(i);
  }
  #draw(n) {
    const me = this.me, div = me?.viewer.getPageView(n - 1)?.div; if (!div) return;
    div.querySelectorAll(":scope > .note-mark, :scope > .note-badge").forEach(e => e.remove());
    if (!div.querySelector("canvas")) return;
    const docs = this.#live().filter(d => !d.resolved.v), here = docs.filter(d => d.anchor.kind === "page" && d.anchor.page === n);
    if (here.length) div.append(btn("💬" + (here.length > 1 ? here.length : ""), e => { e.stopPropagation(); this.focus(here[0].id); }, { className: "note-badge", ariaLabel: "このページのコメント" }));
    const layer = div.querySelector(".textLayer"), mine = docs.filter(d => this.where.get(d.id)?.page === n);
    if (!layer || !mine.length) return;
    const { s, at } = pack(layer), b = div.getBoundingClientRect();
    if (!s) return;
    const k = b.width / div.offsetWidth, W = div.clientWidth * k, H = div.clientHeight * k, X = b.left + div.clientLeft * k, Y = b.top + div.clientTop * k, pc = v => 100 * v + "%";
    for (const d of mine) {
      const h = M.findQuote(d.anchor, s); if (!h) continue;
      for (const r of lines(at.slice(h.from, h.to))) {
        const m = el("div", { className: "note-mark" }); m.dataset.id = d.id;
        Object.assign(m.style, { left: pc((r.left - X) / W), top: pc((r.top - Y) / H), width: pc((r.right - r.left) / W), height: pc((r.bottom - r.top) / H) });
        div.append(m);
      }
    }
    if (this.going && this.where.get(this.going)?.page === n) this.#reveal();
  }
  jump(d) {
    const me = this.me; if (!me) return;
    const w = this.where.get(d.id), page = Math.min(w?.page || d.anchor.page, me.doc.numPages), div = me.viewer.getPageView(page - 1).div;
    this.opt.onJump?.();
    me.box.scrollTop += div.getBoundingClientRect().top - me.box.getBoundingClientRect().top + (w?.page === d.anchor.page ? Math.max(0, d.anchor.y * div.offsetHeight - me.box.clientHeight / 3) : 0);
    this.going = w ? d.id : ""; this.#reveal();
    clearTimeout(this.goingTimer); this.goingTimer = setTimeout(() => { this.going = ""; }, 5000);
  }
  #reveal() {
    const ms = [...this.me.box.querySelectorAll(`.note-mark[data-id="${this.going}"]`)]; if (!ms.length) return;
    const r = ms[0].getBoundingClientRect(), v = this.me.box.getBoundingClientRect();
    if (r.top < v.top + 30 || r.bottom > v.bottom - 30) this.me.box.scrollTop += r.top - v.top - v.height / 3;
    this.going = ""; ms.forEach(m => m.classList.add("flash")); setTimeout(() => ms.forEach(m => m.classList.remove("flash")), 1600);
  }

  // ---------- 文字の選択 ----------
  hidePop() { this.pop.hidden = true; this.picked = null; }
  #picked() {
    const s = getSelection(), me = this.me;
    if (!me || !s.rangeCount || s.isCollapsed) return this.hidePop();
    const r = s.getRangeAt(0), c = r.commonAncestorContainer;
    if (!me.box.contains(c)) return this.hidePop();
    // ページをまたいだときは、最初のページの分だけを使う
    const inside = [...me.box.querySelectorAll(".page")].find(p => { const l = p.querySelector(".textLayer"); return l && r.intersectsNode(l) && picked(l, r).length; });
    if (!inside) return this.hidePop();
    const { s: all, at } = pack(inside.querySelector(".textLayer")), idx = picked(null, r, at), from = idx[0], to = idx.at(-1) + 1;
    const rs = lines(at.slice(from, to)), b = inside.getBoundingClientRect(); if (!rs.length) return this.hidePop();
    let quote = "", prev = null;
    for (const [n, i] of at.slice(from, to)) { // 欧文の語の切れ目だけ空白を戻す
      if (prev && (prev[0] !== n ? /[!-~]/.test(quote.at(-1)) && /[!-~]/.test(n.data[i]) && (/\s$/.test(prev[0].data) || /^\s/.test(n.data) || apart(prev[0], n)) : i > prev[1] + 1)) quote += " ";
      quote += n.data[i]; prev = [n, i];
    }
    this.picked = M.textAnchor(+inside.dataset.pageNumber, (rs[0].top - b.top) / b.height, quote, all.slice(Math.max(0, from - 60), from), all.slice(to, to + 60));
    this.pop.hidden = false;
    if (this.opt.popAt) { const l = rs.at(-1), w = this.pop.offsetWidth, h = this.pop.offsetHeight; Object.assign(this.pop.style, { left: Math.max(4, Math.min(innerWidth - w - 4, l.right - w / 2)) + "px", top: (l.bottom + h + 12 < innerHeight ? l.bottom + 6 : Math.max(4, rs[0].top - h - 6)) + "px" }); }
  }
}
function picked(layer, r, at = pack(layer).at) { // 選択範囲に入っている文字の番号
  const out = []; let node = null, a = 0, b = 0;
  at.forEach(([n, i], k) => {
    if (n !== node) { node = n; const on = r.intersectsNode(n); a = !on ? 1 : n === r.startContainer ? r.startOffset : 0; b = !on ? 0 : n === r.endContainer ? r.endOffset : n.length; }
    if (i >= a && i < b) out.push(k);
  });
  return out;
}
const apart = (a, b) => Math.abs(a.parentElement.getBoundingClientRect().top - b.parentElement.getBoundingClientRect().top) > 3;
function lines(at) { // 文字の並び → 行ごとの長方形
  const out = [], r = document.createRange();
  for (let i = 0, j; i < at.length; i = j) {
    for (j = i + 1; j < at.length && at[j][0] === at[i][0]; j++);
    r.setStart(at[i][0], at[i][1]); r.setEnd(at[j - 1][0], at[j - 1][1] + 1);
    for (const q of r.getClientRects()) {
      if (q.width < .5 || q.height < 1) continue;
      const p = out.at(-1), over = p && Math.min(p.bottom, q.bottom) - Math.max(p.top, q.top) > .5 * Math.min(p.bottom - p.top, q.height);
      if (over && q.left < p.right + q.height && q.right > p.left - q.height) Object.assign(p, { left: Math.min(p.left, q.left), right: Math.max(p.right, q.right), top: Math.min(p.top, q.top), bottom: Math.max(p.bottom, q.bottom) });
      else out.push({ left: q.left, right: q.right, top: q.top, bottom: q.bottom });
    }
  }
  return out;
}
