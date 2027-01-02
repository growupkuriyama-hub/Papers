// KuriTexWork 編集画面
import { Host } from "./host.js";
import { TexEditor } from "./editor.js";
import { PdfPane, FindState, locate } from "./pdfview.js";
import { icons } from "./icons.js";
import { Menubar, ask, $, el } from "./ui.js";
import { Notes } from "../../common/notes.js";

const VERSION = chrome.runtime.getManifest().version;
const host = new Host();
const params = new URLSearchParams(location.search);
let work = params.get("id") || "";
let info = null;            // { id, title, engine, tex }
let ui = null;              // 作品ごとの表示状態
let contents = [], lastWork = "";
let ready = false, writable = false;
let base = "", savedDoc = null, dirty = false, draftOK = true;
let compiled = null;        // 表示中の PDF を作ったときの原稿（Tracker）
let compiling = null, updating = false, savePending = false;
let failedCompile = null;
let file = "";              // 編集中のファイル（分割されていない作品では、いつも主原稿）
let pdfHashes = {};         // 表示中の PDF を作ったときの、各ファイルの照合値
let failing = false;        // 直前の組版が失敗したか
const parked = new Map();   // ほかのファイルへ移る前の対応づけ { compiled, failed, doc }
const here = () => ({ work: info.id, file });
const place = () => file === info.tex ? ui : (ui.files ||= {})[file] ||= { cursor: [0, 0], scroll: { pos: 0, frac: 0 } };

const editor = new TexEditor($("editor"), { onChange: changed, onCursor: showPos, onScroll: remember, onJump: pos => jumpToPdf(pos) });
const pdf = new PdfPane($("pdf"), { onMove: () => { showPdf(); remember(); }, onJump: jumpToTex, onFind: showFind, onShow: me => notes.attach(me) });
// ---------- コメント（スマホ版と共通。原稿とは別のリポジトリに置く） ----------
const notesChannel = new BroadcastChannel("ktw-notes");
const notes = new Notes($("notes"), {
  list: work => host.call("notes", { work }),
  put: async doc => { const r = await host.call("noteSave", { doc }); notesChannel.postMessage(doc.work); return r; },
  sync: async auto => { notesSynced = Date.now(); const r = await host.call("notesSync", { quiet: auto }); if (r.pulled) notesChannel.postMessage(""); },
}, {
  by: "PC", popAt: true,
  onCount: n => { $("tb-notes").textContent = "💬" + (n ? " " + n : ""); },
  onToggle: on => { if (on && ui.layout === "tex") setLayout("both"); ui.notes = on; $("tb-notes").classList.toggle("on", on); remember(); },
});
let notesSynced = 0;
notesChannel.onmessage = ({ data }) => { if (!data || data === info?.id) notes.reload().catch(report); };

// ---------- 状態表示 ----------
let msgTimer = 0;
function say(text, keep = false) {
  $("st-msg").textContent = text;
  clearTimeout(msgTimer);
  if (text && !keep) msgTimer = setTimeout(() => { $("st-msg").textContent = dirty ? "未保存" : ""; }, 8000);
}
function showPos() {
  const l = editor.doc.lineAt(editor.cursor);
  $("st-pos").textContent = `全${editor.doc.lines}行の${l.number}行目、${editor.cursor - l.from}文字目`;
  $("tb-undo").disabled = !writable || !editor.canUndo;
  $("tb-redo").disabled = !writable || !editor.canRedo;
  remember();
}
function showPdf() {
  const n = pdf.pages;
  if (document.activeElement !== $("pdf-page")) $("pdf-page").value = n ? pdf.view.page : "";
  $("pdf-count").textContent = "/ " + n;
  $("pdf-zoom").textContent = pdf.percent + "%";
}
function showGeneration() { $("st-sync").textContent = pdf.gen && (!compiled || compiled.changed || [...parked.values()].some(p => !p.compiled || p.compiled.changed)) ? "PDFは変更前の原稿のものです" : ""; }
function notice(text, ...buttons) {
  const n = $("notice");
  n.replaceChildren(); n.hidden = !text;
  if (text) n.append(el("span", {}, text), ...buttons.map(([label, run]) => el("button", { onclick: () => { notice(""); run?.(); } }, label)));
}
function report(e, where = "") {
  console.warn(where, e);
  say(e.message.split("\n")[0], true);
  return e;
}
async function errorDialog(e) {
  report(e);
  await ask({ title: "KuriTexWork", body: e.message, detail: e.detail, buttons: [["閉じる", null]] });
}

// ---------- 画面状態の記憶 ----------
// 補助プログラム側のファイルに残すので、Chrome の強制終了や拡張機能の入れ直しでも失われない
let memTimer = 0, memLast = "";
function remember() { if (ready) { clearTimeout(memTimer); memTimer = setTimeout(rememberNow, 700); } }
function rememberNow() {
  if (!ready || !info) return;
  if (!document.body.classList.contains("only-pdf")) { const p = place(); p.cursor = [editor.state.selection.main.anchor, editor.cursor]; p.scroll = editor.getScroll(); ui.file = file; }
  if (pdf.cur) ui.pdf = { ...pdf.view };
  const s = JSON.stringify(ui);
  if (s === memLast) return;
  memLast = s;
  host.call("state", { work: info.id, state: ui }).catch(e => console.warn("state", e));
}
const DEFAULTS = { cursor: [0, 0], scroll: { pos: 0, frac: 0 }, split: 50, fontSize: 15, numbers: false, wrap: true, layout: "both", engine: "", pdf: null, notes: false };

function applyLayout() {
  document.body.classList.toggle("only-tex", ui.layout === "tex");
  document.body.classList.toggle("only-pdf", ui.layout === "pdf");
  $("left").style.flexBasis = ui.split + "%";
}
function setLayout(v) { const s = editor.getScroll(); ui.layout = v; applyLayout(); if (v !== "pdf") editor.setScroll(s); remember(); }
function setFont(px) { ui.fontSize = Math.max(8, Math.min(40, px)); editor.setFont(ui.fontSize); remember(); say(`文字の大きさ: ${ui.fontSize}px`); }

// ---------- 保存と下書き ----------
let queue = Promise.resolve(); // 保存・更新・読み直しを順番に行う
function serial(f) { const p = queue.then(f, f); queue = p.catch(() => {}); return p; }

let draftTimer = 0, draftSince = 0;
// Keep one document for undo, drafts, save, sync and compilation.
const plotMarker = "\n% KuriTexManga: Markdown\n";
let plotBox, plotBar, plotSwitch, plotMode = false;
function plotOffset() {
  const at = editor.doc.toString().indexOf(plotMarker);
  return at < 0 ? -1 : at + plotMarker.length;
}
function showPlot(on) {
  const offset = plotOffset();
  plotMode = on && offset >= 0;
  plotBar.hidden = offset < 0;
  plotBox.hidden = !plotMode;
  $("editor").hidden = plotMode;
  plotSwitch.textContent = plotMode ? "TeXソースを編集" : "プロット（MD）に戻る";
  if (plotMode) {
    plotBox.value = editor.doc.sliceString(offset);
    plotBox.readOnly = !writable;
    plotBox.focus();
  } else {
    editor.view.requestMeasure();
    editor.focus();
  }
}
function refreshPlot() {
  if (!plotBox) return;
  const start = plotOffset();
  if (start < 0 && plotMode) return showPlot(false);
  plotBar.hidden = start < 0;
  if (plotMode) {
    const text = editor.doc.sliceString(start);
    if (plotBox.value !== text) plotBox.value = text;
  }
}
function setupPlot() {
  if (!plotBox && plotOffset() < 0) return;
  if (!plotBox) {
    plotBar = document.createElement("div");
    plotBar.style.cssText = "padding:6px 10px;background:#eff4fa;border-bottom:1px solid #ccd6df";
    plotSwitch = document.createElement("button");
    plotSwitch.onclick = () => showPlot(!plotMode);
    plotBar.append(plotSwitch,"　## で4コマに区切り、台詞は「」内に各18字まで");
    plotBox = document.createElement("textarea");
    plotBox.setAttribute("aria-label","プロット（Markdown）");
    plotBox.style.cssText = "flex:1;min-height:0;width:100%;box-sizing:border-box;padding:18px;resize:none;border:0;font:16px/1.85 'Yu Gothic',sans-serif";
    plotBox.oninput = () => {
      const start = plotOffset();
      if (!writable || !plotMode || start < 0) return;
      editor.view.dispatch({changes:{from:start,to:editor.doc.length,insert:editor.state.toText(plotBox.value.replace(/\n/g,editor.eol === "CRLF" ? "\r\n" : "\n"))}});
    };
    $("editor").before(plotBar,plotBox);
  }
  showPlot(true);
}

function changed() {
  refreshPlot();
  if (!ready) return;
  const now = !editor.doc.eq(savedDoc);
  if (now !== dirty) { dirty = now; say(dirty ? "未保存" : "", true); }
  showGeneration();
  draftOK = false;
  draftSince ||= Date.now();
  clearTimeout(draftTimer);
  draftTimer = setTimeout(flushDraft, Math.max(0, Math.min(800, 4000 - (Date.now() - draftSince))));
  remember();
}
async function flushDraft() {
  clearTimeout(draftTimer); draftSince = 0;
  if (!writable || draftOK) return;
  const doc = editor.doc;
  try {
    if (dirty) await host.call("draft", { ...here(), text: editor.text, base });
    else await host.call("dropDraft", here());
    if (editor.doc === doc) draftOK = true;
  } catch (e) { report(e, "draft"); }
}

/** ローカルへ保存する（GitHub には書かない） */
function save(opt = {}) {
  if (!writable) return Promise.resolve(true);
  if (compiling?.running) { savePending = true; flushDraft(); say("組版が終わりしだい保存します", true); return Promise.resolve(false); }
  if (updating) say("更新が終わりしだい保存します", true);
  return serial(() => saveNow(opt));
}
async function saveNow({ force = false, silent = false } = {}) {
  if (!dirty && !force) { if (!silent) say("保存しました"); return true; }
  const doc = editor.doc;
  try {
    const r = await host.call("save", { ...here(), text: editor.text, base, force });
    base = r.hash; savedDoc = doc; dirty = !editor.doc.eq(doc);
    if (dirty) { draftOK = false; flushDraft(); } else { clearTimeout(draftTimer); draftSince = 0; draftOK = true; }
    say(dirty ? "未保存" : "保存しました", dirty);
    channel?.postMessage({ type: "saved" });
    return true;
  } catch (e) {
    if (e.code === "changed") { outsideChanged(); report(e); } else await errorDialog(e);
    return false;
  }
}
function outsideChanged() {
  notice("原稿ファイルが、このタブの外で変更されています。どちらの内容も失われません（選ばなかった方はバックアップに残ります）。",
    ["この画面の内容で保存", () => save({ force: true })],
    ["ファイルの内容を読み込む", () => serial(async () => {
      try {
        const r = await host.call("read", here()), mine = editor.text;
        // 画面側の内容を世代バックアップへ残してから、ファイルの内容に戻す
        if (dirty) { const s = await host.call("save", { ...here(), text: mine, base: r.hash }); await host.call("save", { ...here(), text: r.text, base: s.hash, force: true }); }
        replaceWith(r.text, r.hash);
      } catch (e) { await errorDialog(e); }
    })]);
}
function replaceWith(text, hash) {
  const t = editor.track();
  editor.absorb(t, text); editor.untrack(t);
  base = hash; savedDoc = editor.doc; dirty = false; draftOK = false; flushDraft();
  say("ファイルの内容を読み込みました");
}
async function whenIdle() { while (editor.composing) await new Promise(r => setTimeout(r, 100)); } // 変換中の文字を壊さない

async function checkOutside() {
  if (!ready || !writable || compiling || updating) return;
  await serial(async () => {
    try {
      const { hash } = await host.call("hash", here());
      if (hash === base) return;
      if (dirty) return outsideChanged();
      const r = await host.call("read", here());
      await whenIdle();
      if (dirty) return outsideChanged();
      replaceWith(r.text, r.hash);
    } catch (e) { report(e, "check"); }
  });
  await renewIfStale();
}

// ---------- 組版 ----------
// Local first aid: change only standalone paragraph breaks pinpointed by LuaLaTeX.
function ktwBreaks(doc, errors) {
  const changes = new Map();
  for (const e of errors) {
    if (e.file !== file || !Number.isInteger(e.line) || e.line < 2 || e.line > doc.lines ||
        !/there's no line here to end/i.test(e.msg || "")) return [];
    let n = e.line;
    if (!doc.line(n).text.trim()) n--;
    const l = doc.line(n);
    if (n < 2 || doc.line(n-1).text.trim() || !/^[ \t]*\\{2,3}[ \t]*$/.test(l.text)) return [];
    changes.set(n, {from:l.from, to:l.to, insert:"\\vspace{\\baselineskip}"});
  }
  return [...changes.values()].sort((a,b) => a.from-b.from);
}
let ktwTreating = false;
async function ktwFirstAid(result, snapshot) {
  if (ktwTreating || compiling || updating || !ready || !writable || editor.composing)
    return say("編集可能な状態で、処理が終わってから押してください");
  const original = editor.doc;
  const valid = () => snapshot && snapshot === failedCompile && !dirty &&
    editor.doc === original && original.eq(snapshot.doc) && writable && !compiling && !updating;
  if (!valid()) return say("原稿が変わっています。もう一度組版してください", true);
  const edits = ktwBreaks(original, result.errors);
  if (!edits.length) return say("安全に自動修正できる改行エラーではありません。原稿は変更していません", true);
  ktwTreating = true;
  let trial = null;
  try {
    await chrome.storage.local.set({["firstAid:"+info.id]:{text:editor.text, time:Date.now()}});
    if (!valid()) return say("処理を中止しました。もう一度組版してください");
    editor.setReadOnly(true);
    if (plotBox) plotBox.readOnly = true;
    editor.view.dispatch({changes:edits});
    trial = editor.doc;
    const attempt = {};
    try { await run(null, attempt); } catch (err) { console.warn("First aid compile interrupted", err); }
    if (attempt.verified) return say("応急処置完了　改行 "+edits.length+"か所を修正・再組版しました", true);
    if (editor.doc !== trial || !writable || updating || compiling)
      return say("原稿の状態が変わったため自動復元を停止しました。バックアップを確認してください", true);
    editor.view.dispatch({changes:{from:0,to:trial.length,insert:original}});
    hideOutput();
    const restored = await save({silent:true});
    say(restored ? "組版できなかったため元の原稿に戻しました" : "元の原稿に戻しましたが未保存です。保存状態を確認してください", true);
  } catch (err) {
    say((trial ? "応急処置中にエラー。バックアップを確認してください " : "応急処置を中止しました ")+err.message,true);
  } finally {
    ktwTreating = false;
    if (ready) editor.setReadOnly(!writable);
    if (plotBox) plotBox.readOnly = !writable;
  }
}
async function run(_event, firstAidAttempt) {
  if (!ready) return;
  if (compiling) { if (compiling.running) { say("組版を中止しています", true); host.call("stop").catch(report); } return; }
  if (!writable) return say("閲覧専用のタブでは組版できません");
  compiling = { running: false };
  setRunIcon(true);
  let ok = false;
  try {
    ok = await serial(() => saveNow({ silent: true }));
    if (!ok) return;
    const source = editor.track(savedDoc === editor.doc ? editor.doc : savedDoc);
    if (savedDoc !== editor.doc) { source.changes = editorDiff(savedDoc); }
    compiling.running = true;
    const t0 = Date.now(), tick = setInterval(() => say(`${label}　${((Date.now() - t0) / 1000).toFixed(0)}秒`, true), 1000);
    let label = "組版中", r;
    try { r = await host.call("compile", { work: info.id, engine: ui.engine }, p => { label = p; say(p, true); }); }
    catch (e) { r = {ok:false,errors:[{msg:e.message+" "+(e.detail||"")}]}; }
    finally { clearInterval(tick); }
    if (r.stopped) { editor.untrack(source); say("組版を中止しました"); return; }
    if (!r.ok) {
      if (failedCompile) editor.untrack(failedCompile);
      failedCompile = source; failing = true;
      for (const p of parked.values()) p.failed = null;
      say(`組版エラー: ${r.errors.length}件${pdf.gen ? "（直前の正常なPDFを表示しています）" : ""}`, true);
      showErrors(r);
      return;
    }
    hideOutput();
    if (compiled) editor.untrack(compiled);
    compiled = source; failing = false; parked.clear();
    if (firstAidAttempt) firstAidAttempt.verified = true;
    await chrome.storage.local.remove(stalePdf(info.id));
    await loadPdf();
    channel?.postMessage({ type: "compiled" });
    say(`組版が完了しました（${(r.ms / 1000).toFixed(1)}秒${r.passes > 1 ? `・${r.passes}回処理` : ""}）`);
  } catch (e) { await errorDialog(e); } finally {
    compiling = null;
    setRunIcon(false); showGeneration();
    if (savePending) { savePending = false; save(); }
  }
}
import { groupsFromCatalog, groupForWork } from "../../common/catalog-groups.js";
import { ChangeSet } from "@codemirror/state";
function editorDiff(from) { // 保存の応答を待つ間に入力があった場合の対応づけ
  const a = from.toString(), b = editor.doc.toString();
  let i = 0, j = 0;
  while (i < a.length && i < b.length && a[i] === b[i]) i++;
  while (j < a.length - i && j < b.length - i && a[a.length - 1 - j] === b[b.length - 1 - j]) j++;
  return ChangeSet.of({ from: i, to: a.length - j, insert: editor.doc.slice(i, b.length - j) }, a.length);
}
function setRunIcon(on) {
  $("tb-run").innerHTML = on ? icons.stop : icons.run;
  $("tb-run").title = on ? "タイプセットの中止 (Ctrl+Enter)" : "タイプセット (Ctrl+Enter)";
  $("tb-run").classList.toggle("running", on);
}
async function loadPdf() {
  const { result: m, bin } = await host.send("pdf", { work: info.id, have: pdf.gen });
  pdfHashes = m.hashes || { [info.tex]: m.texHash };
  if (!m.gen) { $("pdf-empty").textContent = "まだ組版していません。\n緑色のボタン（Ctrl+Enter）を押すと、ここに PDF が表示されます。"; return null; }
  if (bin) await pdf.show(bin, m.gen);
  $("pdf-empty").textContent = "";
  showPdf(); showGeneration();
  return m;
}

function hideOutput() { $("output").hidden = true; }
function showErrors(r) {
  const o = $("output"); o.hidden = false;
  const list = el("ul", {}, ...r.errors.map(e => el("li", {}, el("button", { onclick: async () => {
    if (!e.file || !e.line) return say("行番号のないエラーです。ログを確認してください");
    if (!e.file.endsWith(".tex")) return say(`${e.file} の ${e.line} 行目です`);
    if (!await openFile(e.file)) return;
    const t = failedCompile || asIs(), l = t.doc.line(Math.min(e.line, t.doc.lines));
    editor.jump(t.toNow(l.from));
  } }, el("span", { className: "no" }, e.line ? `${e.main ? "" : e.file + " "}${e.line}行目` : "－"), e.ja || e.msg, e.ja ? el("small", {}, e.msg) : ""))));
  const pre = el("pre", { hidden: true });
  o.replaceChildren(el("div", { className: "head" }, el("b", {}, `組版エラー ${r.errors.length}件`),
    ...(r.hasPdf ? [el("button", { onclick: async () => {
      try { await host.call("publishFailed", { work: info.id }); if (compiled) editor.untrack(compiled); compiled = failedCompile || null; failedCompile = null; failing = false; parked.clear(); await loadPdf(); say("エラーのある状態のPDFを表示しています"); }
      catch (e) { errorDialog(e); }
    } }, "このままPDFを表示")] : []),
    el("button", { onclick: () => toggleLog(pre) }, "ログを表示"), el("button", { onclick: hideOutput, title: "閉じる" }, "×")), list, pre);
  const aidSource = failedCompile;
  o.firstElementChild.prepend(el("button", { title: "単独の改行命令を1行分の空きに置換して再組版（ローカル処理）", onclick: () => ktwFirstAid(r, aidSource) }, "応急処置🔧"));
  o.firstElementChild.style.flexWrap = "wrap";
  globalThis.KTWDiagnostics.attach({host,info,engine:r.engine||ui.engine,errors:r.errors,version:VERSION,pre,bar:o.firstElementChild,say});
}
async function toggleLog(pre) {
  if (!pre.hidden) return void (pre.hidden = true);
  try { pre.textContent = (await host.call("log", { work: info.id })).log || "（ログはありません）"; } catch (e) { pre.textContent = e.message; }
  pre.hidden = false; pre.scrollTop = pre.scrollHeight;
}
function showLog() {
  const o = $("output"), pre = el("pre", { hidden: true });
  o.replaceChildren(el("div", { className: "head" }, el("b", {}, "ログ"), el("button", { onclick: hideOutput, title: "閉じる" }, "×")), pre);
  o.hidden = false; toggleLog(pre);
}

// ---------- SyncTeX ----------
async function jumpToPdf(pos) {
  if (!pdf.gen) return say("先に組版してください");
  if (!compiled) return needCompile();
  const then = compiled.toThen(pos), line = compiled.doc.lineAt(then);
  try {
    const r = await host.call("syncView", { ...here(), gen: pdf.gen, line: line.number });
    if (!r.boxes?.length) return say("この行に対応する場所は PDF にありません");
    const strip = s => s.replace(/\s/g, ""), k = then - line.from;
    const before = strip(line.text.slice(0, k)).slice(-24), text = before + strip(line.text.slice(k)).slice(0, 24);
    await pdf.reveal(r.boxes, text ? { text, at: Math.min(before.length, text.length - 1) } : null);
    say(compiled.changed ? "PDFの対応位置へ移動しました（原稿は組版後に変更されています）" : `PDF ${r.boxes[0].page}ページへ移動しました`);
  } catch (e) { syncError(e); }
}
async function jumpToTex(hit) {
  if (compiling || updating) return say("組版または更新が終わってからお試しください");
  try {
    const r = await host.call("syncEdit", { work: info.id, gen: pdf.gen, page: hit.page, x: hit.x, y: hit.y });
    if (!r.found) return say("この場所に対応する原稿が見つかりません");
    if (!r.file.endsWith(".tex")) return say(`対応箇所は ${r.file} の ${r.line} 行目です（原稿欄では .tex だけを開けます）`);
    if (!await openFile(r.file)) return;
    const rough = !compiled && !pdfHashes[file]; // 1.9.1 以前に作った PDF は、分割ファイルの時点を記録していない
    if (!compiled && !rough) return needCompile();
    const at = compiled || asIs(), doc = at.doc, n = Math.max(1, Math.min(r.line, doc.lines)), line = doc.line(n);
    let pos = line.from;
    if (hit.context) { // SyncTeX が示した行の中（隣接行まで）で、クリックした文字の位置を絞る
      const from = doc.line(Math.max(1, n - 1)).from, to = doc.line(Math.min(doc.lines, n + 1)).to;
      const src = doc.sliceString(from, to), map = [];
      let packed = "";
      for (let i = 0; i < src.length; i++) if (!/\s/.test(src[i])) { packed += src[i]; map.push(i); }
      const at = locate(hit.context, packed);
      if (at >= 0) pos = from + map[at];
    }
    if (ui.layout === "pdf") setLayout("both");
    editor.jump(at.toNow(pos));
    say(rough ? `${file} ${r.line}行目へ移動しました（一度組版すると、位置が正確になります）` : at.changed ? "原稿の対応位置へ移動しました（原稿は組版後に変更されています）" : `${file === info.tex ? "原稿" : file} ${doc.lineAt(pos).number}行目へ移動しました`);
  } catch (e) { syncError(e); }
}
const asIs = () => ({ doc: editor.doc, toNow: p => p, changed: false });
function needCompile() { notice("PDF が現在の原稿より古いため、対応位置を正確に示せません。", ["組版する", run], ["閉じる"]); }
async function syncError(e) {
  if (e.code === "stale") { compiled = null; parked.clear(); await loadPdf().catch(() => {}); return needCompile(); }
  report(e);
}

// ---------- GitHub との同期（送信は「Up決定🔥」だけ） ----------
async function upload() {
  if (!ready || updating) return;
  if (!writable) return say("閲覧専用のタブでは更新できません");
  if (compiling) return say("組版が終わってからお試しください");
  updating = true; $("tb-update").disabled = $("tb-upload").disabled = true;
  try {
    const next = await withFile(async take => {
      const r = await host.call("upload", { work: info.id }, p => say(p, true));
      if (r.pulled.length) await take();
      return r;
    });
    if (!next) return;
    if (next.status === "conflict") { say("競合があります。原稿も GitHub も変更していません", true); await conflict(next); return; }
    say({
      uptodate: "GitHub と同じ内容です（変更はありません）",
      pushed: `GitHub に反映しました（${names(next.pushed)}）`,
      pulled: `GitHub の変更を取り込みました（${names(next.pulled)}）`,
      merged: `GitHub の変更を取り込み、こちらの変更も反映しました（${names([...new Set([...next.pushed, ...next.pulled])])}）`,
    }[next.status], true);
  } catch (e) { say(""); await errorDialog(e); } finally {
    updating = false; $("tb-update").disabled = $("tb-upload").disabled = !writable;
  }
}
/** 画面の編集を保存してから f を行う。f に渡す take は、書き換わった原稿を画面へ入れる（通信中に打った文字は残す） */
function withFile(f) {
  return serial(async () => {
    if (!await saveNow({ silent: true })) return;
    const at = editor.track(savedDoc);
    at.changes = editorDiff(savedDoc);
    try { return await f(() => takeFile(at)); } finally { editor.untrack(at); }
  });
}
// ---------- リフレッシュ（開いている作品を GitHub の内容で上書きし、PDF も作り直す） ----------
async function refresh() {
  if (!ready || updating) return;
  if (!writable) return say("閲覧専用のタブでは更新できません");
  if (compiling) return say("組版が終わってからお試しください");
  updating = true; fullButton.disabled = $("tb-update").disabled = $("tb-upload").disabled = true;
  let r;
  try {
    r = await withFile(async take => {
      const r = await host.call("refresh", { work: info.id }, p => say(p, true));
      if (r.pulled.length) await take();
      return r;
    });
  } catch (e) { say(""); await errorDialog(e); } finally {
    updating = false; fullButton.disabled = false; $("tb-update").disabled = $("tb-upload").disabled = !writable;
  }
  if (!r) return;
  if (r.lost) overwritten([info]);
  await renewPdf(r.pulled.length > 0, r.pulled.length ? `GitHub の最新版にしました（${names(r.pulled)}）` : "GitHub と同じ内容です（変更はありません）");
}
function overwritten(works) {
  notice(`GitHub に送っていない変更を上書きしました: ${names(works.map(w => w.title))}。上書き前の内容は、控えの「上書き前」フォルダーにあります。`,
    ...works.slice(0, 3).map(w => [`控えを開く（${w.title}）`, () => host.call("openFolder", { work: w.id, kind: "backup" }).catch(errorDialog)]), ["閉じる"]);
}
/** 原稿や図版が変わったか、表示中の PDF が今の原稿のものでなければ、組版して PDF を新しくする */
async function renewPdf(changed, text) {
  say(text, true);
  try {
    if (!changed) { const m = await host.call("pdf", { work: info.id, have: pdf.gen }); if (m.gen && m.fresh) return; }
  } catch (e) { return report(e, "pdf"); }
  const done = {};
  await run(null, done);
  if (done.verified) say(text + "。PDF も新しくしました", true);
}
// 全刷新で原稿が変わったほかの作品は、次に開いたとき（開いていれば、そのタブに戻ったとき）に組版する
const stalePdf = id => "stalePdf:" + id;
async function renewIfStale() {
  if (!ready || !writable || compiling || updating) return;
  const k = stalePdf(info.id);
  if (!(await chrome.storage.local.get(k))[k] || compiling || updating) return;
  await chrome.storage.local.remove(k);
  await renewPdf(true, "全刷新で原稿が新しくなっています");
}
// ---------- 全刷新（PC の Papers・Research-Library と、取得済みの全作品の原稿を GitHub の最新版にする） ----------
async function fullRefresh() {
  if (compiling || updating) return say("組版または更新が終わってから押してください");
  updating = true; fullButton.disabled = $("tb-update").disabled = $("tb-upload").disabled = true;
  const mine = ready && writable;
  let r, text = "";
  try {
    const f = async take => {
      say("GitHub に接続しています", true);
      const r = await host.call("fullRefresh", {}, t => say(t, true));
      if (r.works.some(w => w.id === info?.id && !w.error)) { if (take) await take(); else if (ready) await reloadReadOnly(); }
      return r;
    };
    r = await (mine ? withFile(f) : serial(() => f()));
    if (!r) return;
    const clones = r.clones, bad = r.works.filter(w => w.error), good = r.works.filter(w => !w.error), over = good.filter(w => w.lost);
    const others = good.filter(w => !(mine && w.id === info.id));
    if (others.length) await chrome.storage.local.set(Object.fromEntries(others.map(w => [stalePdf(w.id), true])));
    if (over.length) overwritten(over);
    const sum = f => clones.reduce((n, c) => n + f(c), 0), lost = [["未コミットの変更", c => c.dirty.length], ["未送信のコミット", c => c.unpushed], ["未登録ファイル", c => c.overwrite.length]].map(([n, f]) => [n, sum(f)]).concat([["未送信の原稿", good.reduce((n, w) => n + w.lost, 0)]]).filter(x => x[1]);
    text = clones.every(c => c.latest) && !good.length ? "Papers・Research-Library と原稿は、すでに GitHub の最新版です"
      : `全刷新が完了しました。原稿の更新: ${good.length}作品` + (lost.length ? `（上書き: ${lost.map(x => x.join(" ") + "件").join("、")}）` : "");
    if (bad.length) {
      text = `全刷新: ${bad.length}作品の原稿を最新版にできませんでした`;
      say(text, true);
      await ask({ title: "全刷新", body: "次の作品の原稿は、最新版にできませんでした（ほかは完了しています）。", detail: bad.map(w => `${w.title}: ${w.error}`).join("\n"), buttons: [["閉じる", null]] });
    }
    say(text, true);
  } catch (e) { r = null; say(""); await errorDialog(e); } finally {
    updating = false; fullButton.disabled = false; $("tb-update").disabled = $("tb-upload").disabled = !(ready && writable);
  }
  const me = r?.works.find(w => w.id === info?.id);
  if (r && mine && !me?.error) await renewPdf(!!me, text);
}
// ---------- KuriTexWork 自体のバージョン更新（押したときだけ） ----------
const upgradeChannel = new BroadcastChannel("ktw-upgrade");
upgradeChannel.onmessage = async ({ data }) => { // ほかのタブ: 編集内容を退避してから知らせる
  if (data !== "prepare") return;
  if (compiling || updating) return upgradeChannel.postMessage("busy");
  rememberNow(); await flushDraft();
  if (writable && dirty && !draftOK) upgradeChannel.postMessage("busy");
};
async function upgrade() {
  if (compiling || updating) return say("組版または更新が終わってから押してください");
  $("tb-upgrade").disabled = true;
  try {
    say("新しい版があるか確認しています", true);
    const v = await host.call("upgradeCheck");
    say("");
    const list = a => a.map(n => "・" + n).join("\n") + "\n\n";
    if (!v.newer && v.contents) { // 作品一覧だけの更新。タブを開き直さず、原稿にも触れない
      if (!await ask({ title: "作品一覧の更新があります", body: list(v.works) + `KuriTexWork 本体は最新です（${v.current}）。`, buttons: [["やめる", null], ["更新する", true]] })) return;
      await host.call("upgradeContents", { contents: v.contents });
      await loadContents();
      await refreshMenuGroups();
      return void say("作品一覧を更新しました。「コンテンツ」から開けます", true);
    }
    if (!v.newer) return void await ask({ title: "GrowUp🌱", body: `最新の版です（${v.current}）。`, buttons: [["閉じる", null]] });
    if (!await ask({ title: `新しい版 ${v.latest} があります（今の版: ${v.current}）`, body: (v.notes.length ? list(v.notes) : "") + (v.works.length ? "作品一覧\n" + list(v.works) : "") + "拡張機能と補助プログラムを更新し、開いている KuriTexWork のタブを自動で開き直します（Chrome の再起動は不要です）。\n原稿・作品の設定・未保存の編集はそのまま残ります。", buttons: [["やめる", null], ["更新する", true]] })) return;
    if (writable && !await save()) return;
    let busy = false;
    const listen = ({ data }) => { if (data === "busy") busy = true; };
    upgradeChannel.addEventListener("message", listen);
    upgradeChannel.postMessage("prepare");
    await new Promise(r => setTimeout(r, 1500));
    upgradeChannel.removeEventListener("message", listen);
    if (busy) return void await ask({ title: "GrowUp🌱", body: "ほかのタブが組版中か、保存できない状態です。終わってからもう一度押してください。", buttons: [["閉じる", null]] });
    await host.call("upgrade", { version: v.latest }, t => say(t, true));
    rememberNow(); await flushDraft();
    // 拡張機能を読み直すとタブは閉じるため、同じ並びで開き直す（background.js）
    const tabs = [];
    for (const c of await chrome.runtime.getContexts({ contextTypes: ["TAB"] })) {
      const t = await chrome.tabs.get(c.tabId).catch(() => null);
      if (t) tabs.push({ url: c.documentUrl, windowId: t.windowId, index: t.index, active: t.active, pinned: t.pinned });
    }
    await chrome.storage.local.set({ reopen: { at: Date.now(), tabs }, upgraded: { from: v.current, to: v.latest } });
    chrome.runtime.reload();
  } catch (e) { say(""); await errorDialog(e); } finally { $("tb-upgrade").disabled = false; }
}

const names = l => l.length > 3 ? `${l.slice(0, 2).join("、")} ほか${l.length - 2}件` : l.join("、");
async function takeFile(at) {
  let r;
  try { r = await host.call("read", here()); } catch (e) {
    if (e.code !== "nofile") throw e;
    parked.delete(file = info.tex); // 開いていた分割ファイルが GitHub で無くなった
    return openText(true);
  }
  await whenIdle();
  editor.absorb(at, r.text);
  base = r.hash; savedDoc = editor.state.toText(r.text); dirty = !editor.doc.eq(savedDoc); draftOK = false; flushDraft();
}
async function conflict(r) {
  const canBoth = r.conflicts.some(c => c.text);
  const choice = await ask({
    title: "GitHub とこのPCで、同じ箇所が変更されています",
    body: `対象: ${r.conflicts.map(c => c.path + (c.deleted ? "（GitHub では削除）" : "")).join("、")}\n\nまだ何も変更していません。両方の内容は「競合の控え」フォルダーに保存しました。\nどのように進めますか？`,
    buttons: [["あとで決める", null], ["控えを開く", "folder"], ["GitHub の内容にする", "theirs"], ["このPCの内容にする", "mine"], ...(canBoth ? [["両方を原稿に入れて自分で直す", "both"]] : [])],
  });
  if (choice === "folder") { await host.call("openFolder", { work: info.id, kind: "conflict" }).catch(report); return conflict(r); }
  if (!choice) return;
  await serial(async () => {
    if (!await saveNow({ silent: true })) return;
    const at = editor.track(savedDoc);
    at.changes = editorDiff(savedDoc);
    try { await host.call("resolve", { work: info.id, choice }); await takeFile(at); } finally { editor.untrack(at); }
  });
  if (choice === "both") {
    const marked = r.conflicts.filter(c => c.text && c.path.endsWith(".tex")).map(c => c.path);
    if (marked.length && !marked.includes(file)) await openFile(marked[0], true);
    const i = editor.doc.toString().search(/^<<<<<<< /m);
    if (i >= 0) editor.jump(i);
    notice("両方の内容を原稿に入れました。「<<<<<<<」から「>>>>>>>」までを直し、目印の行を消してから、「Up決定🔥」を押してください。", ["次の競合箇所へ", nextMarker], ["閉じる"]);
    say("");
  } else { say("競合を解消しました。PC の変更を送信するには「Up決定🔥」を押してください。", true); }
}
function nextMarker() {
  const s = editor.doc.toString(), re = /^<<<<<<< /gm;
  re.lastIndex = editor.cursor + 1;
  const m = re.exec(s) || (re.lastIndex = 0, re.exec(s));
  if (!m) return say("競合の目印はもうありません");
  editor.jump(m.index);
  notice("「<<<<<<<」から「>>>>>>>」までを直し、目印の行を消してください。", ["次の競合箇所へ", nextMarker], ["閉じる"]);
}

// ---------- 同じ作品を複数のタブで開いた場合 ----------
let channel = null, release = null;
function takeLock() {
  channel = new BroadcastChannel("ktw:" + info.id);
  channel.onmessage = async ({ data }) => {
    if (data.type === "handover" && writable) { // 別のタブから編集を引き継ぐ依頼
      if (compiling || updating || !await save()) return channel.postMessage({ type: "refuse" });
      rememberNow(); setWritable(false); release?.(); lockQueue();
    }
    if (data.type === "refuse" && !writable) say("編集中のタブが処理中か、保存できない状態のため、切り替えられません", true);
    if (data.type === "saved" && !writable) reloadReadOnly();
    if (data.type === "compiled" && !writable) { compiled = null; parked.clear(); await loadPdf().catch(report); await adoptPdf(); }
  };
  return new Promise(done => navigator.locks.request("ktw:" + info.id, { ifAvailable: true }, lock => {
    if (!lock) { done(false); lockQueue(); return; }
    done(true);
    return new Promise(r => { release = r; });
  }));
}
function lockQueue() { // 編集中のタブが閉じられるか譲ってくれたら、このタブで編集できるようにする
  notice("この作品は別のタブで編集中のため、このタブは閲覧専用です。", ["編集中のタブへ移動", focusOther], ["このタブで編集する", () => { channel.postMessage({ type: "handover" }); setTimeout(() => { if (!writable) readOnlyNotice(); }, 1500); }]);
  setTimeout(() => navigator.locks.request("ktw:" + info.id, async () => {
    await openText(true); await loadPdf().catch(report); await adoptPdf();
    notice(""); say("このタブで編集できます");
    return new Promise(r => { release = r; });
  }), 300);
}
function readOnlyNotice() {
  notice("この作品は別のタブで編集中のため、このタブは閲覧専用です。", ["編集中のタブへ移動", focusOther], ["このタブで編集する", () => channel.postMessage({ type: "handover" })]);
}
async function focusOther() {
  readOnlyNotice();
  const me = await chrome.tabs.getCurrent();
  const all = await chrome.runtime.getContexts({ contextTypes: ["TAB"] });
  const t = all.find(c => c.tabId !== me.id && new URL(c.documentUrl).searchParams.get("id") === info.id);
  if (t) { await chrome.tabs.update(t.tabId, { active: true }); await chrome.windows.update(t.windowId, { focused: true }); }
}
async function reloadReadOnly() {
  const r = await host.call("read", here()).catch(report);
  if (r?.text != null && !writable) { const t = editor.track(); editor.absorb(t, r.text); editor.untrack(t); savedDoc = editor.doc; base = r.hash; dirty = false; }
}
function setWritable(on) {
  writable = on; editor.setReadOnly(!on);
  if (plotBox) plotBox.readOnly = !on;
  for (const id of ["tb-save", "tb-run", "tb-update", "tb-upload"]) $(id).disabled = !on;
  showPos();
}

// ---------- 作品を開く ----------
async function openText(canWrite) {
  const r = await host.call("read", here());
  ready = false;
  const { scroll: s, cursor: c } = place(), was = parked.get(file);
  parked.delete(file); showFiles(r.files);
  editor.load(r.text, { readOnly: !canWrite, numbers: ui.numbers, wrap: ui.wrap, fontSize: ui.fontSize });
  compiled = failedCompile = null;
  base = r.hash; savedDoc = editor.doc; dirty = false; draftOK = true;
  $("st-eol").textContent = editor.eol;
  ready = true;
  if (info.id === "kanazawa" && !info.state?.kanazawaEngineMigrated) remember();
  if (was?.compiled) compiled = editor.adopt(was.compiled, was.doc);
  failedCompile = was?.failed ? editor.adopt(was.failed, was.doc) : failing ? editor.track() : null;
  const saved = editor.track(); // 組版済み PDF との対応づけの起点（保存済みの内容）
  if (canWrite && r.draft && r.draft.text !== r.text) {
    if (r.draft.base === r.hash) {
      editor.absorb(saved, r.draft.text);
      say(`${r.draft.time} の未保存の編集を復元しました（Ctrl+S で保存）`, true);
    } else {
      const text = r.draft.text, t = editor.track();
      notice(`${r.draft.time} の未保存の編集がありますが、その後にファイルが変更されています。`,
        ["未保存の編集を表示する", () => { editor.absorb(t, text); editor.untrack(t); }], ["破棄してファイルの内容で続ける", () => { draftOK = false; flushDraft(); }]);
    }
  }
  pendingBaseline = saved;
  if (!compiled && pdf.gen && pdfHashes[file] === r.hash) compiled = saved;
  showGeneration();
  const len = editor.doc.length;
  editor.view.dispatch({ selection: { anchor: Math.min(c[0], len), head: Math.min(c[1], len) } });
  if (s) editor.setScroll(s);
  setWritable(canWrite);
  setupPlot();
  document.fonts?.ready.then(() => s && editor.setScroll(s));
}
let pendingBaseline = null;
function showFiles(files) { // 原稿が複数のファイルに分かれている作品でだけ、切り替え欄を出す
  const box = $("tb-file"), list = files.includes(file) ? files : [...files, file];
  box.replaceChildren(...list.map(f => el("option", { value: f }, f)));
  box.value = file; box.hidden = list.length < 2;
}
/** 同じ作品の別の .tex ファイルを原稿欄に開く。編集中の内容は先に保存する */
async function openFile(rel, syncing = false) {
  if (rel === file) return true;
  if (!ready || compiling || (updating && !syncing)) { say("組版または更新が終わってから切り替えてください"); return false; }
  return serial(async () => {
    const from = file;
    await whenIdle();
    editor.setReadOnly(true); // 切り替え中に打った文字が消えないよう、止めておく
    try {
      if (writable && dirty && !await saveNow({ silent: true })) return false;
      await flushDraft(); rememberNow();
      parked.set(from, { compiled, failed: failedCompile, doc: editor.doc });
      file = rel;
      await openText(writable);
      remember();
      return true;
    } catch (e) {
      file = from; parked.delete(from); ready = true;
      await errorDialog(e);
      return false;
    } finally { editor.setReadOnly(!writable); $("tb-file").value = file; }
  });
}
async function adoptPdf() { // 表示する PDF が保存済み原稿から作られたものなら、SyncTeX をすぐ使える
  const m = await host.call("pdf", { work: info.id, have: pdf.gen }).catch(() => null);
  if (m?.gen && m.gen === pdf.gen && (m.hashes || { [info.tex]: m.texHash })[file] === base && pendingBaseline && !compiled) {
    compiled = writable ? pendingBaseline : editor.track();
  }
  showGeneration();
}

function placeholder(...kids) { const p = $("placeholder"); p.hidden = !kids.length; p.replaceChildren(...kids); }

async function start() {
  setRunIcon(false);
  Object.entries({ "tb-save": "save", "tb-undo": "undo", "tb-redo": "redo", "tb-find": "find", "pdf-search": "find" }).forEach(([id, i]) => { $(id).innerHTML = icons[i]; });
  for (const id of ["tb-save", "tb-run", "tb-update", "tb-upload", "tb-undo", "tb-redo"]) $(id).disabled = true;
  ui = { ...DEFAULTS };
  try {
    const hello = await host.call("hello");
    if (hello.version !== VERSION) notice(`拡張機能（${VERSION}）と補助プログラム（${hello.version}）の版が異なります。install.bat を実行し、chrome://extensions で KuriTexWork を再読み込みしてください。`, ["閉じる"]);
    await loadContents();
    if (!work) {
      work = lastWork;
      if (!contents.some(c => c.id === work)) work = contents[0]?.id || "";
      if (!work) return placeholder("登録された作品がありません。設定ファイル config\\contents.json を確認してください。");
      history.replaceState(null, "", "editor.html?id=" + encodeURIComponent(work));
    }
    info = await host.call("open", { work });
  } catch (e) {
    return placeholder(e.message, el("div", { className: "detail" }, e.detail || ""), el("button", { onclick: () => location.reload() }, "再試行"));
  }
  document.title = info.title;
  ui = { ...DEFAULTS, engine: info.engine, ...info.state };
  if (!$("tb-engine").querySelector(`[value="${ui.engine}"]`)) ui.engine = info.engine;
  if (info.id === "kanazawa" && !ui.kanazawaEngineMigrated) {
    if (ui.engine === "xelatex") ui.engine = "pdflatex";
    ui.kanazawaEngineMigrated = true;
  }
  $("tb-engine").value = ui.engine;
  if (ui.pdf) Object.assign(pdf.view, ui.pdf);
  applyLayout();
  await openWork();
}
async function openWork() {
  try {
    if (!info.ready) {
      const p = el("div", {}, "準備しています");
      placeholder(`「${info.title}」を GitHub から取得します（初回のみ）。\nこの作品のフォルダーだけを取得し、ほかの資料は取得しません。`, p);
      await host.call("fetchInitial", { work: info.id }, t => { p.textContent = t; });
      info.ready = true;
    }
    const mine = await takeLock();
    file = ui.file || info.tex;
    try { await openText(mine); } catch (e) {
      if (file === info.tex) throw e;
      file = info.tex; await openText(mine); // 前回開いていた分割ファイルが無くなっている
    }
    placeholder();
    await loadPdf();
    await adoptPdf();
    editor.focus();
    if (ui.notes) { $("tb-notes").classList.add("on"); notes.toggle(true, true); }
    notes.open(info.id).catch(report);
    await afterUpgrade();
    renewIfStale().catch(report);
  } catch (e) {
    placeholder(e.message, el("div", { className: "detail" }, e.detail || ""), el("button", { onclick: () => { placeholder(); openWork(); } }, "再試行"));
  }
}
async function afterUpgrade() { // 更新後、最初の1タブだけで結果を知らせる
  const { upgraded: u } = await chrome.storage.local.get("upgraded");
  if (!u || document.hidden) return;
  await chrome.storage.local.remove("upgraded");
  if (u.to === VERSION) notice(`KuriTexWork を ${u.from} から ${u.to} に更新しました。不具合があれば KuriTexWork フォルダーの restore-previous.bat で前の版に戻せます。`, ["閉じる"]);
  else notice(`${u.to} への更新が反映されていません。chrome://extensions で KuriTexWork の丸い矢印（再読み込み）を押してください。`, ["閉じる"]);
}
async function loadContents() {
  const r = await host.call("contents");
  contents = r.contents; lastWork = r.last?.id || "";
  if (r.problems?.length) notice("作品設定に誤りがあります: " + r.problems.join(" ／ "), ["閉じる"]);
}

/** 作品の切り替え。未保存の内容は先にローカルへ保存する */
async function openContent(id) {
  if (id === info?.id) return;
  if (compiling?.running || updating) return say("組版または更新が終わってから切り替えてください");
  if (ready && writable && dirty && !await save()) return;
  rememberNow();
  location.href = "editor.html?id=" + encodeURIComponent(id);
}

// ---------- メニュー ----------
const folder = kind => () => host.call("openFolder", { work: info.id, kind }).catch(errorDialog);
const W = () => ready && writable;
async function taggedMenu(tag) {
  try {
    const res = await fetch(chrome.runtime.getURL("contents.json"), { cache: "no-store" });
    if (!res.ok) throw new Error("contents.json: " + res.status);
    const catalog = (await res.json()).contents;
    const byId = new Map(catalog.map(c => [c.id, c]));
    let entries;
    try {
      await loadContents();
      entries = contents.map(c => ({ ...byId.get(c.id), ...c }));
    } catch (e) {
      if (tag === "content") throw e;
      entries = catalog;
    }
    return entries.filter(c => groupForWork(c, menuGroups) === tag).map(c => {
      if (c.pending) return [c.title, "", () => {}, false];
      return { label: c.title, href: "editor.html?id=" + encodeURIComponent(c.id),
        run: () => openContent(c.id), checked: c.id === info?.id };
    });
  } catch (e) {
    return [["設定ファイルを読めません", "", () => errorDialog(e), true]];
  }
}
async function readMenuGroups() {
  try {
    const r = await fetch(chrome.runtime.getURL("contents.json"), { cache: "no-store" });
    if (!r.ok) throw new Error("contents.json: " + r.status);
    return groupsFromCatalog(await r.json());
  } catch { return groupsFromCatalog({}); }
}
let menuGroups = await readMenuGroups();
const menusFor = groups => [
  ["ファイル", () => [
    ["保存", "Ctrl+S", () => save(), W()],
    ["保存した内容に戻す", "", revert, W() && dirty],
    ["PDFを別名で保存", "", exportPdf, !!pdf.gen], null,
    ["リフレッシュ✨", "", refresh, W()], ["Up決定🔥", "", upload, W()], null,
    ["作品のフォルダーを開く", "", folder("work"), ready],
    ["自動バックアップを開く", "", folder("backup"), !!info],
    ["競合の控えを開く", "", folder("conflict"), !!info],
  ]],
  ["編集", () => [
    ["元に戻す", "Ctrl+Z", () => editor.undo(), W() && editor.canUndo],
    ["やり直し", "Ctrl+Y", () => editor.redo(), W() && editor.canRedo], null,
    ["切り取り", "Ctrl+X", () => { editor.focus(); document.execCommand("cut"); }, W()],
    ["コピー", "Ctrl+C", () => { editor.focus(); document.execCommand("copy"); }, ready],
    ["貼り付け", "Ctrl+V", paste, W()], null,
    ["すべて選択", "Ctrl+A", () => { editor.view.dispatch({ selection: { anchor: 0, head: editor.doc.length } }); editor.focus(); }, ready],
  ]],
  ["検索", () => [
    ["検索", "Ctrl+F", () => editor.find(), ready],
    ["次を検索", "Ctrl+G", () => editor.findNext(), ready],
    ["前を検索", "Ctrl+Shift+G", () => editor.findPrevious(), ready],
    ["置換", "Ctrl+H", () => editor.replacePanel(), W()],
    ["行を指定して移動", "Alt+G", () => editor.gotoLinePanel(), ready], null,
    ["PDF内を検索", "", openFind, !!pdf.gen],
    ["PDFの対応位置を表示", "Ctrl+'", () => jumpToPdf(editor.cursor), !!pdf.gen],
  ]],
  ["フォーマット", () => [
    ["行番号表示", "", () => { ui.numbers = !ui.numbers; editor.setNumbers(ui.numbers); remember(); }, ready, ui.numbers],
    ["行の折り返し", "", () => { ui.wrap = !ui.wrap; editor.setWrap(ui.wrap); remember(); }, ready, ui.wrap], null,
    ["文字を大きく", "Ctrl+ホイール", () => setFont(ui.fontSize + 1), ready],
    ["文字を小さく", "Ctrl+ホイール", () => setFont(ui.fontSize - 1), ready],
    ["標準の大きさ", "", () => setFont(DEFAULTS.fontSize), ready], null,
    ["コメントアウト", "", () => editor.command("comment"), W()],
    ["コメントアウトの解除", "", () => editor.command("uncomment"), W()],
  ]],
  ["タイプセット", () => [
    [compiling ? "タイプセットの中止" : "タイプセット", "Ctrl+Enter", run, W()], null,
    ...[...$("tb-engine").options].map(o => [o.textContent, "", () => setEngine(o.value), ready, ui.engine === o.value]), null,
    ["ログの表示", "", showLog, ready],
    ["診断設定", "", () => globalThis.KTWDiagnostics.settings(), true],
    ["補助ファイルを削除する", "", async () => { try { await host.call("clean", { work: info.id }); say("補助ファイルを削除しました"); } catch (e) { errorDialog(e); } }, W() && !compiling],
  ]],
  ...groups.map(([tag, label]) => [label, () => taggedMenu(tag)]),
  ["ウィンドウ", () => [
    ["原稿とPDF", "", () => setLayout("both"), !!info, ui.layout === "both"],
    ["原稿のみ", "", () => setLayout("tex"), !!info, ui.layout === "tex"],
    ["PDFのみ", "", () => setLayout("pdf"), !!info, ui.layout === "pdf"],
    ["コメント💬", "", () => notes.toggle(), ready, ui.notes],
    ["左右を同じ幅にする", "", () => { ui.split = 50; setLayout("both"); }, !!info], null,
    ["PDFを幅に合わせる", "", () => pdf.setScale("page-width"), !!pdf.gen, isNaN(pdf.view.scale)],
    ["PDFを100%で表示", "", () => pdf.setScale("1"), !!pdf.gen, pdf.view.scale === "1"],
    ["PDFを右に回転", "", () => pdf.rotate(90), !!pdf.gen],
    ["PDFを左に回転", "", () => pdf.rotate(-90), !!pdf.gen],
  ]],
  ["ヘルプ", () => [
    ["操作の一覧", "", help, true],
    ["動作環境の確認", "", async () => { try { say("確認しています", true); const { text } = await host.call("environment"); say(""); await ask({ title: "動作環境", body: text, buttons: [["閉じる", null]] }); } catch (e) { errorDialog(e); } }, true], null,
    ["KuriTexWorkについて", "", () => ask({ title: "KuriTexWork " + VERSION, body: "Chrome のタブで使う、TeXworks 風の LaTeX 執筆環境です。\nTeXworks 本体は含まず、画面と操作を独自に再実装しています。\n\n使用部品: CodeMirror 6（MIT）、PDF.js（Apache License 2.0）\nTeXworks は TeXworks 開発チームの著作物です。", buttons: [["閉じる", null]] }), true],
  ]],
  ["全刷新", null, fullRefresh, icons.blank],
];
const menuBar = new Menubar($("menubar"), menusFor(menuGroups), () => ready && editor.focus());
let fullButton;
function setFullButton() {
  fullButton = $("menubar").lastElementChild;
  fullButton.title = "PC の Papers・Research-Library と、KuriTexWork の全作品の原稿を GitHub の最新版で上書きします（確認なしで、すぐ動きます）";
}
setFullButton();
async function refreshMenuGroups() {
  const next = await readMenuGroups();
  if (JSON.stringify(next) === JSON.stringify(menuGroups)) return;
  menuGroups = next;
  menuBar.setMenus(menusFor(menuGroups));
  setFullButton();
}

function help() {
  return ask({ title: "操作の一覧", buttons: [["閉じる", null]], body: [
    "Ctrl+Enter　　タイプセット／中止（Ctrl+T は Chrome の新規タブのため）",
    "Ctrl+S　　　　ローカルに保存（GitHub には書き込みません）",
    "Ctrl+クリック　原稿 ⇔ PDF の対応位置へ移動（SyncTeX。分割された原稿は、該当のファイルを開きます）",
    "Ctrl+'　　　　カーソル位置を PDF で表示",
    "Ctrl+F　　　　検索（PDF側をクリックした後なら PDF 内を検索）",
    "Ctrl+H　　　　置換　　Ctrl+G / F3　次を検索",
    "Alt+G　　　　 行を指定して移動",
    "Ctrl+ホイール　原稿側は文字の大きさ、PDF側は表示倍率",
    "PDFの文字を選ぶ　「💬 コメント」でその場所にメモ（スマホ版と同期。原稿は変えません）",
    "「リフレッシュ✨」で GitHub の最新版に上書きして PDF も更新、「Up決定🔥」で GitHub に送信",
    "「全刷新」でPCの Papers・Research-Library と全作品の原稿を GitHub の最新版で上書き",
  ].join("\n") });
}
async function revert() {
  if (!await ask({ title: "保存した内容に戻す", body: "最後に保存した後の編集を取り消します。（取り消した後も Ctrl+Z で戻せます）", buttons: [["やめる", null], ["戻す", true]] })) return;
  const t = editor.track(); editor.absorb(t, savedDoc.sliceString(0, savedDoc.length, editor.state.lineBreak)); editor.untrack(t);
}
async function paste() {
  editor.focus();
  try { const t = (await navigator.clipboard.readText()).replace(/\r\n?/g, "\n"); if (t) editor.view.dispatch(editor.state.replaceSelection(t.replace(/\n/g, editor.state.lineBreak)), { userEvent: "input.paste", scrollIntoView: true }); }
  catch { say("貼り付けは Ctrl+V をお使いください"); }
}
async function exportPdf() {
  try {
    const { bin } = await host.send("pdf", { work: info.id, have: "" });
    const a = el("a", { href: URL.createObjectURL(new Blob([bin], { type: "application/pdf" })), download: info.title.replace(/[\\/:*?"<>|]/g, "_") + ".pdf" });
    a.click(); setTimeout(() => URL.revokeObjectURL(a.href), 60000);
  } catch (e) { errorDialog(e); }
}
function setEngine(v) { ui.engine = v; $("tb-engine").value = v; rememberNow(); }

// ---------- 操作の割り当て ----------
$("tb-run").onclick = run;
$("tb-engine").onchange = e => { setEngine(e.target.value); editor.focus(); };
$("tb-file").onchange = async e => { await openFile(e.target.value); $("tb-file").value = file; editor.focus(); };
$("tb-save").onclick = () => { save(); editor.focus(); };
$("tb-undo").onclick = () => editor.undo();
$("tb-redo").onclick = () => editor.redo();
$("tb-find").onclick = () => ready && editor.find();
$("tb-update").onclick = refresh;
$("tb-upload").onclick = upload;
$("tb-upgrade").onclick = upgrade;
$("tb-notes").onclick = () => ready && notes.toggle();
$("pdf-in").onclick = () => pdf.zoom(1.1);
$("pdf-out").onclick = () => pdf.zoom(1 / 1.1);
$("pdf-fit").onclick = () => pdf.setScale("page-width");
$("pdf-search").onclick = openFind;
$("pdf-page").onfocus = e => e.target.select();
$("pdf-page").onkeydown = e => {
  if (e.key !== "Enter") return;
  const n = parseInt(e.target.value.normalize("NFKC"), 10);
  e.target.blur();
  if (n >= 1 && n <= pdf.pages) pdf.goto(n); else showPdf();
};
$("pdf-page").onblur = showPdf;

function openFind() { if (!pdf.gen) return; $("pdf-findbar").hidden = false; $("pf-text").select(); $("pf-text").focus(); if ($("pf-text").value) doFind(); }
function closeFind() { $("pdf-findbar").hidden = true; pdf.find(""); $("pf-count").textContent = ""; }
let findTimer = 0;
function doFind(o = {}) { pdf.find($("pf-text").value, { caseSensitive: $("pf-case").checked, ...o }); if (!$("pf-text").value) $("pf-count").textContent = ""; }
$("pf-text").oninput = e => { if (e.isComposing) return; clearTimeout(findTimer); findTimer = setTimeout(doFind, 200); };
$("pf-text").addEventListener("compositionend", () => { clearTimeout(findTimer); findTimer = setTimeout(doFind, 50); });
$("pf-text").onkeydown = e => {
  if (e.isComposing) return;
  if (e.key === "Enter") { e.preventDefault(); doFind({ again: true, prev: e.shiftKey }); }
  if (e.key === "Escape") closeFind();
};
$("pf-next").onclick = () => doFind({ again: true });
$("pf-prev").onclick = () => doFind({ again: true, prev: true });
$("pf-case").onchange = () => doFind();
$("pf-close").onclick = closeFind;
function showFind(state, count) {
  if (!$("pf-text").value) return;
  $("pf-count").textContent = state === FindState.NOT_FOUND ? "見つかりません" : count?.total ? `${count.current} / ${count.total}件` : "";
}

let inPdf = false;
document.addEventListener("pointerdown", e => { inPdf = !!e.target.closest?.("#right"); }, true);
document.addEventListener("focusin", e => { if (e.target.closest?.("#editor")) inPdf = false; });
window.addEventListener("keydown", e => {
  if (e.isComposing || e.keyCode === 229 || $("dialog").open) return; // 変換中は何もしない
  if (!e.ctrlKey || e.altKey) return;
  if (e.key === "Enter" && e.target.closest?.("#notes")) return; // コメントの入力欄では「保存」
  const k = e.key.toLowerCase(), go = f => { e.preventDefault(); e.stopPropagation(); f(); };
  if (k === "enter" && !e.shiftKey) go(run);
  else if (k === "s" && !e.shiftKey) go(() => save());
  else if (k === "'" || (e.shiftKey && e.code === "Digit7")) go(() => ready && jumpToPdf(editor.cursor));
  else if (k === "f" && !e.shiftKey) go(() => inPdf && pdf.gen ? openFind() : ready && editor.find());
}, true);
$("editor").addEventListener("wheel", e => { if (e.ctrlKey) { e.preventDefault(); if (ready && e.deltaY) setFont(ui.fontSize + (e.deltaY < 0 ? 1 : -1)); } }, { passive: false });

$("divider").addEventListener("pointerdown", e => {
  e.preventDefault();
  const d = $("divider"), box = $("panes").getBoundingClientRect(), s = editor.getScroll();
  d.setPointerCapture(e.pointerId); document.body.classList.add("dragging");
  const move = m => { ui.split = Math.max(10, Math.min(90, 100 * (m.clientX - box.left) / box.width)); $("left").style.flexBasis = ui.split + "%"; };
  const up = () => { d.removeEventListener("pointermove", move); document.body.classList.remove("dragging"); editor.setScroll(s); remember(); };
  d.addEventListener("pointermove", move);
  d.addEventListener("lostpointercapture", up, { once: true });
});

window.addEventListener("focus", () => { memLast = ""; remember(); checkOutside(); if (ready && Date.now() - notesSynced > 60000) notes.sync(true); });
document.addEventListener("visibilitychange", () => { if (document.hidden) { rememberNow(); flushDraft(); } });
window.addEventListener("pagehide", () => { rememberNow(); flushDraft(); });
window.addEventListener("beforeunload", e => { if (writable && dirty && !draftOK) { flushDraft(); e.preventDefault(); } });

start();
