// KuriTexWork Android 版（閲覧専用）の画面全体の制御
import { Pane } from "./pdfview.js";
import { BASE, META, current, install, latest, newer } from "./shared.js";
const $ = id => document.getElementById(id), LIST = "https://raw.githubusercontent.com/growupkuriyama-hub/Papers/main/Software/KuriTexWork/config/contents.json";
const PDFS = "kuritexwork-pdf", listKey = BASE + "__contents", pdfKey = id => BASE + "__pdf/" + encodeURIComponent(id);
const store = { get(k) { try { return JSON.parse(localStorage.getItem("ktw-" + k)); } catch { return null; } }, set(k, v) { try { localStorage.setItem("ktw-" + k, JSON.stringify(v)); } catch { } } };
let works = [], open = null, busy = false, toastTimer;

const toast = t => { $("toast").textContent = t; $("toast").hidden = false; clearTimeout(toastTimer); toastTimer = setTimeout(() => $("toast").hidden = true, 3500); };
const reason = e => e instanceof TypeError ? "通信できませんでした。電波の状態をご確認ください。" : e.message;
function ask(text, buttons) {
  return new Promise(res => {
    const d = $("dlg"); let v = null; $("msg").textContent = text;
    $("btns").replaceChildren(...buttons.map(([label, val]) => { const b = document.createElement("button"); b.textContent = label; b.onclick = () => { v = val; d.close(); }; return b; }));
    d.onclose = () => res(v); d.showModal();
  });
}
const pane = new Pane($("pane"), (n, all) => { $("page").textContent = `${n} / ${all}`; savePos(); }, (m, s) => $("count").textContent = m?.total ? `${m.current}/${m.total}` : s === 1 ? "なし" : "");
let posTimer; const savePos = () => { clearTimeout(posTimer); posTimer = setTimeout(flush, 400); };
const flush = () => { clearTimeout(posTimer); const p = pane.position(); if (open && p) store.set("pos-" + open.id, p); };
addEventListener("visibilitychange", () => { if (document.hidden) flush(); });

function check(j) { // 作品一覧の検査。誤りがあれば取り込まない
  if (!Array.isArray(j?.contents) || !j.contents.length) throw new Error("作品一覧の形式が正しくありません");
  const ids = new Set();
  for (const c of j.contents) {
    const path = [c.directory, c.pdf].join("/");
    if (!/^[a-z0-9_-]+$/.test(c.id) || ids.has(c.id) || !c.title || !/^[\w.-]+\/[\w.-]+$/.test(c.repository) || !c.branch || !c.pdf || path.split("/").includes("..")) throw new Error("作品一覧に誤りがあります: " + (c.title || c.id));
    ids.add(c.id);
  }
  return j.contents;
}
async function loadList() {
  const saved = await (await caches.open(META)).match(listKey);
  if (saved) try { return check(await saved.json()); } catch { }
  return check(await (await fetch(BASE + "contents.json")).json());
}
const saved = async id => (await caches.open(PDFS)).match(pdfKey(id));
const day = t => new Date(+t).toLocaleString("ja-JP", { month: "numeric", day: "numeric", hour: "numeric", minute: "2-digit" });

async function home() {
  $("works").replaceChildren(...await Promise.all(works.map(async w => {
    const li = document.createElement("li"), b = document.createElement("button"), s = document.createElement("small"), r = await saved(w.id);
    b.textContent = w.title; s.textContent = r ? `${r.headers.get("x-from") === "file" ? "端末から取り込み" : "取得"} ${day(r.headers.get("x-time"))}` : "未取得";
    b.append(s); b.onclick = () => { location.hash = w.id; }; li.append(b); return li;
  })));
}
async function keep(id, buf, from, etag = "") {
  if (!new TextDecoder("latin1").decode(buf.slice(0, 1024)).includes("%PDF-")) throw new Error("PDF ではないファイルでした");
  await (await caches.open(PDFS)).put(pdfKey(id), new Response(buf, { headers: { "Content-Type": "application/pdf", "x-time": String(Date.now()), "x-from": from, "x-etag": etag } }));
  navigator.storage?.persist?.();
}
// 戻り値: "new"（取り込んだ）・"same"（変更なし）・"private"（公開されていない）
async function pull(w) {
  const old = await saved(w.id), path = [w.repository, w.branch, w.directory, w.pdf].join("/").split("/").filter(Boolean).map(encodeURIComponent).join("/");
  const r = await fetch("https://raw.githubusercontent.com/" + path, { cache: "no-cache", credentials: "omit" });
  if (r.status === 404) return "private";
  if (!r.ok) throw new Error("GitHub から取得できませんでした（" + r.status + "）");
  const etag = r.headers.get("etag") || "", buf = await r.arrayBuffer();
  if (old && old.headers.get("x-from") === "github") {
    const a = new Uint8Array(await old.arrayBuffer()), b = new Uint8Array(buf);
    if (a.length === b.length && a.every((x, i) => x === b[i])) return "same";
  }
  await keep(w.id, buf, "github", etag); return "new";
}
const choose = () => new Promise(res => { const f = $("file"); f.value = ""; f.onchange = () => res(f.files[0] || null); f.oncancel = () => res(null); f.click(); });
async function importFile(w) {
  if (!await ask(`「${w.title}」は公開リポジトリに PDF がないため、自動では取得できません。\nGitHub アプリやブラウザで PDF を端末に保存してから、そのファイルを選んでください。選んだ PDF はこの端末の中だけに保存されます。`, [["端末の PDF を選ぶ", 1], ["やめる", 0]])) return false;
  const f = await choose(); if (!f) return false;
  await keep(w.id, await f.arrayBuffer(), "file"); return true;
}
async function render(w) { const r = await saved(w.id); if (r && open === w) await pane.open(new Uint8Array(await r.arrayBuffer()), store.get("pos-" + w.id)); }

async function route() {
  flush(); if ($("dlg").open) $("dlg").close();
  const w = works.find(x => x.id === location.hash.slice(1));
  pane.close(); open = w || null; $("findbar").hidden = true; $("count").textContent = "";
  $("home").hidden = !!w; $("view").hidden = !w; document.title = w ? w.title + " - KuriTexWork" : "KuriTexWork";
  if (!w) return home();
  $("title").textContent = w.title; $("page").textContent = "–";
  try {
    if (!await saved(w.id)) { toast("PDF を取得しています…"); const s = await pull(w); $("toast").hidden = true; if (s === "private" && open === w && !await importFile(w)) { if (open === w) leave(); return; } }
    await render(w);
  } catch (e) { if (open === w) { await ask(reason(e), [["閉じる", 0]]); if (open === w) leave(); } }
}
const leave = () => { location.hash = ""; };
addEventListener("hashchange", route);
$("back").onclick = leave;

// 「ファイル更新✨」: 開いている PDF だけを取り直す
$("refresh").onclick = async () => {
  const w = open; if (!w || busy) return; busy = true; $("refresh").disabled = true;
  try {
    toast("確認しています…");
    let s = await pull(w); if (s === "private") { $("toast").hidden = true; s = await importFile(w) ? "new" : ""; }
    if (s === "new") { flush(); await render(w); toast("新しい PDF に入れ替えました"); } else if (s === "same") toast("すでに最新です");
  } catch (e) { $("toast").hidden = true; await ask(reason(e) + "\n表示中の PDF はそのままです。", [["閉じる", 0]]); }
  finally { busy = false; $("refresh").disabled = false; }
};
// 「GrowUp🌱」: アプリ本体と作品一覧だけを更新する。保存済みの PDF と読んだ位置には触れない
$("grow").onclick = async () => {
  if (busy) return; busy = true; $("grow").disabled = true;
  try {
    toast("新しい版を確認しています…");
    const cur = (await current())?.version || VERSION, v = await latest(), up = newer(v.version, cur);
    const r = await fetch(LIST, { cache: "no-cache", credentials: "omit" }); if (!r.ok) throw new Error("作品一覧を取得できませんでした（" + r.status + "）");
    const j = await r.json(), next = check(j), changed = JSON.stringify(next) !== JSON.stringify(works);
    $("toast").hidden = true;
    if (!up && !changed) { await ask(`最新版です（${cur}）。`, [["閉じる", 0]]); return; }
    const notes = [];
    if (up) notes.push(`新しい版 ${v.version} があります（今の版 ${cur}）。`, ...(v.notes || []).map(n => "・" + n));
    if (changed) { const add = next.filter(n => !works.some(w => w.id === n.id)); notes.push(add.length ? "追加される作品: " + add.map(a => a.title).join("、") : "作品一覧が変更されています。"); }
    if (!await ask(notes.join("\n") + "\n\n保存済みの PDF と読んだ位置はそのまま残ります。", [["更新する", 1], ["あとで", 0]])) return;
    if (up) await install(v, (a, b) => toast(`取得と検証 ${a} / ${b}`));
    if (changed) await (await caches.open(META)).put(listKey, Response.json(j));
    if (up) { store.set("updated", v.version); location.reload(); return; }
    works = next; await home(); toast("作品一覧を更新しました");
  } catch (e) { $("toast").hidden = true; await ask(reason(e) + "\n今の版のまま、何も変えていません。", [["閉じる", 0]]); }
  finally { busy = false; $("grow").disabled = false; }
};
$("plus").onclick = () => pane.zoom(1.25); $("minus").onclick = () => pane.zoom(.8); $("fit").onclick = () => pane.fit();
$("page").onclick = () => { const n = parseInt(prompt("移動先のページ番号") || "", 10), all = pane.cur?.viewer.pagesCount; if (n >= 1 && n <= all) pane.goto(n); };
$("find").onclick = () => { $("findbar").hidden = false; $("q").focus(); };
$("fclose").onclick = () => { $("findbar").hidden = true; $("count").textContent = ""; pane.endFind(); };
let last = ""; const search = back => { const q = $("q").value.trim(); if (!q) return; pane.find(q, q === last && !!$("count").textContent, back); last = q; };
$("q").onkeydown = e => { if (e.key === "Enter" && !e.isComposing) { search(false); $("q").blur(); } };
$("next").onclick = () => search(false); $("prev").onclick = () => search(true);

$("ver").textContent = VERSION;
works = await loadList();
await route();
if (store.get("updated") === VERSION) { store.set("updated", null); toast(`${VERSION} に更新しました`); }
navigator.serviceWorker?.register("sw.js").catch(() => { });
