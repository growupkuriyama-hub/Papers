// メニューバーと確認ダイアログ
export const $ = id => document.getElementById(id);
export function el(tag, props = {}, ...kids) {
  const e = Object.assign(document.createElement(tag), props);
  e.append(...kids);
  return e;
}

/** menus は [表示, items]、または押すとすぐ動く [表示, null, 処理, アイコン]（末尾に置く）。
    items() が返す項目: null=区切り、[表示, キー, 処理, 有効, チェック]、または {label, href, run, checked}（リンク） */
export class Menubar {
  constructor(bar, menus, onClose) {
    this.bar = bar; this.onClose = onClose; this.open = -1;
    this.setMenus(menus);
    document.addEventListener("pointerdown", e => { if (this.open >= 0 && !e.target.closest(".menu, #menubar")) this.close(); }, true);
    window.addEventListener("blur", () => this.close(false));
    window.addEventListener("keydown", e => this.key(e), true);
  }
  setMenus(menus) {
    this.close(false);
    this.bar.replaceChildren();
    this.menus = menus;
    this.count = menus.filter(m => m[1]).length;
    menus.forEach(([label, items, run, icon], i) => {
      if (items) return;
      const b = el("button", { className: "action", onclick: () => { this.close(false); run(); } }, label);
      b.setAttribute("role", "menuitem"); b.insertAdjacentHTML("beforeend", icon);
      menus[i].button = b;
    });
    menus.forEach(([label], i) => this.bar.append(menus[i].button || el("button", {
      textContent: label, role: "menuitem",
      onpointerdown: e => { if (e.button) return; e.preventDefault(); this.open === i ? this.close() : this.show(i); },
      onpointerenter: () => { if (this.open >= 0 && this.open !== i) this.show(i); },
      onclick: e => { if (e.detail === 0) this.show(i); },
    })));
  }
  async show(i) {
    this.close(false);
    this.open = i;
    const button = this.bar.children[i], menu = el("div", { className: "menu", role: "menu" });
    button.classList.add("open");
    this.menu = menu;
    const items = await this.menus[i][1]();
    if (this.menu !== menu) return;
    for (const it of items) {
      if (!it) { menu.append(document.createElement("hr")); continue; }
      const link = !Array.isArray(it);
      const [label, key, run, enabled = true, checked] = link ? [it.label, "", it.run, true, it.checked] : it;
      // 作品はリンクにして、Ctrl＋クリックとホイールクリックで新しいタブに開けるようにする
      const b = link ? el("a", { href: it.href, draggable: false }, label) : el("button", {}, label);
      b.setAttribute("role", "menuitem");
      if (key) b.append(el("kbd", {}, key));
      if (checked) b.classList.add("on");
      if (!enabled) b.setAttribute("aria-disabled", "true");
      b.onpointerenter = () => this.mark(b);
      b.onclick = e => {
        if (link && (e.ctrlKey || e.metaKey || e.shiftKey)) return this.close(false);
        e.preventDefault();
        if (!enabled) return;
        this.close();
        run();
      };
      if (link) b.onauxclick = () => this.close(false);
      menu.append(b);
    }
    if (!items.length) menu.append(el("div", { className: "note" }, "登録された作品はありません"));
    const r = button.getBoundingClientRect();
    menu.style.left = r.left + "px"; menu.style.top = r.bottom + "px";
    document.body.append(menu);
  }
  mark(b) { this.menu.querySelector(".hl")?.classList.remove("hl"); if (b.getAttribute("aria-disabled") !== "true") b.classList.add("hl"); }
  close(focus = true) {
    if (this.open < 0) return;
    this.bar.children[this.open].classList.remove("open");
    this.menu?.remove(); this.menu = null; this.open = -1;
    if (focus) this.onClose();
  }
  key(e) {
    if (this.open < 0 || !this.menu) return;
    const list = [...this.menu.querySelectorAll("[role=menuitem]:not([aria-disabled=true])")], i = list.findIndex(b => b.classList.contains("hl")), n = this.count;
    const act = {
      Escape: () => this.close(), ArrowLeft: () => this.show((this.open + n - 1) % n), ArrowRight: () => this.show((this.open + 1) % n),
      ArrowDown: () => list.length && this.mark(list[(i + 1) % list.length]), ArrowUp: () => list.length && this.mark(list[(i + list.length) % list.length === i ? list.length - 1 : (i <= 0 ? list.length : i) - 1]),
      Enter: () => list[i]?.click(),
    }[e.key];
    e.preventDefault(); e.stopPropagation();
    act?.();
  }
}

export function ask({ title, body, detail, buttons }) {
  const d = $("dialog");
  if (d.open) d.close();
  return new Promise(resolve => {
    let value = null;
    const row = el("div", { className: "buttons" }, ...buttons.map(([label, v]) => el("button", { onclick: () => { value = v; d.close(); } }, label)));
    d.replaceChildren(el("h2", {}, title), el("pre", {}, body), ...(detail ? [el("details", {}, el("summary", {}, "詳細"), el("div", { className: "detail" }, detail))] : []), row);
    d.addEventListener("close", () => resolve(value), { once: true });
    d.showModal();
    row.lastChild.focus();
  });
}
