// 原稿エディタ（CodeMirror 6）。配色は TeXworks の syntax-patterns.txt の [LaTeX] に合わせる
import { EditorState, Compartment, StateField, StateEffect, ChangeSet, EditorSelection } from "@codemirror/state";
import { EditorView, keymap, lineNumbers, highlightActiveLine, highlightActiveLineGutter, highlightSpecialChars, ViewPlugin, MatchDecorator, Decoration } from "@codemirror/view";
import { history, historyKeymap, standardKeymap, insertTab, indentLess, undo, redo, undoDepth, redoDepth } from "@codemirror/commands";
import { search, searchKeymap, openSearchPanel, findNext, findPrevious, gotoLine, highlightSelectionMatches } from "@codemirror/search";
import { bracketMatching } from "@codemirror/language";
import { diff } from "@codemirror/merge";

const PATTERN = /(\\(?:begin|end)\s*\{[^}]*\})|(\\usepackage\s*(?:\[[^\]]*\]\s*)?\{[^}]*\})|(\\(?:[\p{L}@]+|.))|(%.*)|([$#^_{}&])/gu;
const MARKS = ["tx-env", "tx-package", "tx-command", "tx-comment", "tx-special"].map(c => Decoration.mark({ class: c }));
const matcher = new MatchDecorator({ regexp: PATTERN, decoration: m => MARKS[m.slice(1).findIndex(Boolean)] });
const latexColors = ViewPlugin.fromClass(class {
  constructor(v) { this.decorations = matcher.createDeco(v); }
  update(u) { this.decorations = matcher.updateDeco(u, this.decorations); }
}, { decorations: p => p.decorations });

const setFlash = StateEffect.define();
const flashField = StateField.define({
  create: () => Decoration.none,
  update(d, tr) {
    d = d.map(tr.changes);
    for (const e of tr.effects) if (e.is(setFlash))
      d = e.value == null ? Decoration.none : Decoration.set([Decoration.line({ class: "sync-flash" }).range(tr.state.doc.lineAt(e.value).from)]);
    return d;
  },
  provide: f => EditorView.decorations.from(f),
});

const PHRASES = {
  "Find": "検索", "Replace": "置換", "next": "次へ", "previous": "前へ", "all": "すべて選択", "match case": "大文字/小文字を区別",
  "by word": "単語単位", "regexp": "正規表現", "replace": "置換", "replace all": "すべて置換", "close": "閉じる",
  "current match": "現在の一致", "replaced $ matches": "$ 個置換しました", "replaced match on line $": "$ 行目を置換しました",
  "on line": "行", "Go to line": "移動先の行番号", "go": "移動", "Control character": "制御文字", "Selection deleted": "選択範囲を削除しました",
};

/** 変更の追跡: ある時点の原稿 → 現在の原稿 の位置対応を保つ */
class Tracker {
  constructor(doc) { this.doc = doc; this.changes = ChangeSet.empty(doc.length); }
  toNow(pos) { return this.changes.mapPos(Math.min(pos, this.doc.length), 1); }
  toThen(pos) { return this.changes.invertedDesc.mapPos(pos, 1); }
  get changed() { return !this.changes.empty; }
}

export class TexEditor {
  #trackers = new Set(); #readOnly = new Compartment(); #numbers = new Compartment(); #wrap = new Compartment(); #font = new Compartment(); #flashTimer = 0;

  constructor(parent, { onChange, onCursor, onScroll, onJump }) {
    this.on = { onChange, onCursor };
    this.view = new EditorView({ parent });
    this.onJump = onJump;
    this.view.scrollDOM.addEventListener("scroll", onScroll, { passive: true });
  }

  /** text: 保存済みの原稿 */
  load(text, { readOnly, numbers, wrap, fontSize }) {
    this.#trackers.clear();
    // 改行が混在する原稿は、保存で勝手に統一しないよう CR を文字として保つ
    const crlf = (text.match(/\r\n/g) || []).length, cr = (text.match(/\r/g) || []).length, lf = (text.match(/\n/g) || []).length;
    this.eol = cr === 0 ? "LF" : crlf === cr && crlf === lf ? "CRLF" : "混在";
    const sep = this.eol === "CRLF" ? "\r\n" : "\n";
    this.view.setState(EditorState.create({
      doc: EditorState.create({ extensions: EditorState.lineSeparator.of(sep) }).toText(text),
      extensions: [
        EditorState.lineSeparator.of(sep),
        EditorView.clipboardInputFilter.of(t => t.replace(/\r\n?|\n/g, sep)),
        this.#readOnly.of(EditorState.readOnly.of(readOnly)),
        this.#numbers.of(numbers ? lineNumbers() : []),
        this.#wrap.of(wrap ? EditorView.lineWrapping : []),
        this.#font.of(this.#fontTheme(fontSize)),
        EditorState.phrases.of(PHRASES),
        EditorState.tabSize.of(4),
        EditorView.contentAttributes.of({ spellcheck: "false", autocorrect: "off", lang: "ja", "aria-label": "LaTeX 原稿" }),
        history({ minDepth: 2000 }), highlightSpecialChars(), highlightActiveLine(), highlightActiveLineGutter(),
        bracketMatching({ brackets: "(){}[]（）「」『』【】" }), latexColors, flashField, search({ top: false }), highlightSelectionMatches({ minSelectionLength: 2 }),
        EditorView.domEventHandlers({ mousedown: (e, v) => this.#mousedown(e, v) }),
        keymap.of([
          { key: "Alt-g", run: gotoLine, preventDefault: true },
          { key: "Mod-h", run: v => this.replacePanel(v), preventDefault: true },
          { key: "Tab", run: insertTab, shift: indentLess },
          ...searchKeymap.filter(k => ["Mod-f", "F3", "Mod-g", "Escape"].includes(k.key)), ...historyKeymap, ...standardKeymap,
        ]),
        EditorView.updateListener.of(u => {
          if (u.docChanged) {
            for (const t of this.#trackers) t.changes = t.changes.compose(u.changes);
            this.on.onChange();
          }
          if (u.docChanged || u.selectionSet) this.on.onCursor();
        }),
      ],
    }));
  }

  #fontTheme(px) { return EditorView.theme({ "&": { fontSize: px + "px" } }); }
  #mousedown(e, v) {
    if (e.button !== 0 || !(e.ctrlKey || e.metaKey) || v.composing) return false;
    const pos = v.posAtCoords({ x: e.clientX, y: e.clientY }, false);
    e.preventDefault();
    v.dispatch({ selection: { anchor: pos } });
    v.focus();
    this.onJump(pos);
    return true;
  }

  get state() { return this.view.state; }
  get doc() { return this.view.state.doc; }
  get text() { return this.view.state.sliceDoc(); }
  get composing() { return this.view.composing || this.view.compositionStarted; }
  get cursor() { return this.view.state.selection.main.head; }
  get canUndo() { return undoDepth(this.state) > 0; }
  get canRedo() { return redoDepth(this.state) > 0; }
  undo() { undo(this.view); this.view.focus(); }
  redo() { redo(this.view); this.view.focus(); }
  find() { openSearchPanel(this.view); }
  findNext() { findNext(this.view); }
  findPrevious() { findPrevious(this.view); }
  gotoLinePanel() { gotoLine(this.view); }
  replacePanel(v = this.view) { openSearchPanel(v); v.dom.querySelector(".cm-search input[name=replace]")?.focus(); return true; }
  focus() { this.view.focus(); }

  track(doc = this.doc) { const t = new Tracker(doc); this.#trackers.add(t); return t; }
  untrack(t) { this.#trackers.delete(t); }
  /** 別のファイルを開く前に使っていた tracker を、開き直した原稿で引き継ぐ。was: 離れたときの原稿 */
  adopt(t, was) {
    const a = was.toString(), b = this.doc.toString();
    if (a !== b) t.changes = t.changes.compose(ChangeSet.of(diff(a, b, { scanLimit: 2000, timeout: 300 }).map(c => ({ from: c.fromA, to: c.toA, insert: this.doc.slice(c.fromB, c.toB) })), a.length));
    this.#trackers.add(t);
    return t;
  }

  /** tracker の時点の原稿が text に変わったものとして取り込む。その後の編集は保たれる */
  absorb(tracker, text) {
    const target = this.state.toText(text);
    // CodeMirror の内部表現は改行を1文字で数えるため、\n に揃えて差分を取る
    const a = tracker.doc.toString(), b = target.toString();
    const changes = diff(a, b, { scanLimit: 2000, timeout: 300 }).map(c => ({ from: c.fromA, to: c.toA, insert: target.slice(c.fromB, c.toB) }));
    if (!changes.length) return;
    const cs = ChangeSet.of(changes, a.length).map(tracker.changes);
    this.view.dispatch({ changes: cs, userEvent: "input.sync", filter: false });
  }

  setReadOnly(on) { this.view.dispatch({ effects: this.#readOnly.reconfigure(EditorState.readOnly.of(on)) }); }
  setNumbers(on) { this.view.dispatch({ effects: this.#numbers.reconfigure(on ? lineNumbers() : []) }); }
  setWrap(on) { this.view.dispatch({ effects: this.#wrap.reconfigure(on ? EditorView.lineWrapping : []) }); }
  setFont(px) { const p = this.getScroll(); this.view.dispatch({ effects: this.#font.reconfigure(this.#fontTheme(px)) }); this.setScroll(p); }

  command(name) { // 書式メニュー
    const { state } = this, toggle = name === "comment";
    const lines = new Set();
    for (const r of state.selection.ranges) for (let n = state.doc.lineAt(r.from).number; n <= state.doc.lineAt(r.to).number; n++) lines.add(n);
    const changes = [];
    for (const n of lines) {
      const l = state.doc.line(n);
      if (toggle) changes.push({ from: l.from, insert: "%" });
      else { const m = /^\s*%/.exec(l.text); if (m) changes.push({ from: l.from + m[0].length - 1, to: l.from + m[0].length }); }
    }
    if (changes.length && !state.readOnly) this.view.dispatch({ changes, userEvent: "input" });
    this.focus();
  }

  jump(pos, flash = true) {
    pos = Math.max(0, Math.min(pos, this.doc.length));
    this.view.dispatch({ selection: EditorSelection.cursor(pos), effects: [EditorView.scrollIntoView(pos, { y: "center" }), ...(flash ? [setFlash.of(pos)] : [])] });
    this.view.focus();
    if (flash) {
      clearTimeout(this.#flashTimer);
      this.#flashTimer = setTimeout(() => this.view.dispatch({ effects: setFlash.of(null) }), 1800);
    }
  }

  // スクロール位置は「画面最上段の行＋その中のずれ」で記憶し、折り返し幅が変わっても復元できるようにする
  getScroll() {
    const top = this.view.scrollDOM.getBoundingClientRect().top - this.view.documentTop;
    const b = this.view.lineBlockAtHeight(top);
    return { pos: b.from, frac: b.height ? (top - b.top) / b.height : 0 };
  }
  setScroll({ pos, frac }) {
    pos = Math.min(pos, this.doc.length);
    this.view.dispatch({ effects: EditorView.scrollIntoView(pos, { y: "start", yMargin: 0 }) });
    const adjust = n => requestAnimationFrame(() => {
      const b = this.view.lineBlockAt(pos);
      const top = this.view.scrollDOM.getBoundingClientRect().top - this.view.documentTop;
      const want = b.top + b.height * Math.max(0, frac);
      if (Math.abs(top - want) > 0.5) this.view.scrollDOM.scrollTop += want - top;
      if (n > 0) adjust(n - 1);
    });
    adjust(4);
  }
}
