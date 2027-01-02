// KuriTexWork Android 版（PDF の閲覧とコメント）の画面全体の制御
import "./embed-share.js";
import { groupsFromCatalog, groupForWork, sameCatalog } from "../../src/common/catalog-groups.js";
import { Pane } from "./pdfview.js";
import { Notes } from "../../src/common/notes.js";
import * as store2 from "./notes-store.js";
import { BASE, META, current, install, latest, newer } from "./shared.js";
const $ = id => document.getElementById(id), LIST = "https://raw.githubusercontent.com/growupkuriyama-hub/Papers/main/Software/KuriTexWork/config/contents.json";
const PDFS = "kuritexwork-pdf", listKey = BASE + "__contents", pdfKey = id => BASE + "__pdf/" + encodeURIComponent(id);
const store = { get(k) { try { return JSON.parse(localStorage.getItem("ktw-" + k)); } catch { return null; } }, set(k, v) { try { localStorage.setItem("ktw-" + k, JSON.stringify(v)); } catch { } } };
let works = [], groups = groupsFromCatalog({}, EMBED), open = null, busy = false, toastTimer;

const toast = t => { $("toast").textContent = t; $("toast").hidden = false; clearTimeout(toastTimer); toastTimer = setTimeout(() => $("toast").hidden = true, 3500); };
const reason = e => e instanceof TypeError ? "通信できませんでした。電波の状態をご確認ください。" : e.message;
function ask(text, buttons) {
  return new Promise(res => {
    const d = $("dlg"); let v = null; $("msg").textContent = text;
    $("btns").replaceChildren(...buttons.map(([label, val]) => { const b = document.createElement("button"); b.textContent = label; b.onclick = () => { v = val; d.close(); }; return b; }));
    d.onclose = () => res(v); d.showModal();
  });
}
const pane = new Pane($("pane"), (n, all) => { $("page").textContent = `${n} / ${all}`; savePos(); }, (m, s) => $("count").textContent = m?.total ? `${m.current}/${m.total}` : s === 1 ? "なし" : "", me => notes.attach(me));
// ---------- コメント（PC 版と共通の画面。まずこの端末に保存し、つながったときに GitHub と同期する） ----------
const notes = new Notes($("notes"), { list: store2.list, put: store2.put, sync: async () => { if (!ckeyOf()) return "この端末だけに保存しています。鍵を登録すると PC 版と同期します。"; if (!navigator.onLine) throw new Error("通信できません。つながったときに送ります。"); try { await store2.sync(ckeyOf()); } catch (e) { throw e instanceof TypeError ? new Error("通信できませんでした。") : e; } } }, {
  by: "スマホ", bubble: $("pane"), tell: toast, onCount: n => { $("memo").textContent = "💬" + (n || ""); }, onState: () => memobar(), onMode: () => memobar(),
  onToggle: on => { if (on) history.pushState({ notes: 1 }, ""); else if (history.state?.notes) history.back(); }, // Android の「戻る」で一覧だけを閉じる
  extra: () => { if (ckeyOf() && !/鍵/.test(notes.status)) return []; const b = document.createElement("button"); b.textContent = "鍵を登録する"; b.onclick = async () => { if (await askKey("", "write") === "saved") notes.sync(false); }; return [" ", b]; },
});
function memobar() { // 💬 を押している間だけ出す細い帯。PDF はそのまま動かせる
  $("memobar").hidden = !notes.mode; $("memo").classList.toggle("on", notes.mode); $("memo").ariaPressed = notes.mode;
  const bad = !ckeyOf() || /鍵/.test(notes.status); $("memokey").hidden = !bad;
  $("memostate").textContent = bad ? "タップして書く（未同期）" : /まだ同期|保存できません/.test(notes.status) ? "タップして書く（未送信あり）" : "タップした所に書けます";
}
$("memo").onclick = () => { if (!pane.cur?.ready) return; if (notes.isOpen) notes.toggle(false); notes.setMode(!notes.mode); };
$("memolist").onclick = () => notes.toggle(true);
$("memokey").onclick = async () => { if (await askKey("", "write") === "saved") notes.sync(false); };
if (history.state?.notes) history.replaceState(null, ""); // 一覧を開いたまま終了した後の起動
addEventListener("popstate", () => { if (notes.isOpen) notes.toggle(false, true); });
addEventListener("online", () => notes.sync(true));
addEventListener("visibilitychange", () => { if (!document.hidden && open) notes.sync(true); });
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
  return { works: j.contents, groups: groupsFromCatalog(j, EMBED) };
}
const changedList = next => !sameCatalog({ works, groups }, next);
function adoptList(next) { works = next.works; groups = next.groups; }
async function cacheList(j, next) {
  await (await caches.open(META)).put(listKey, Response.json(j));
  adoptList(next);
}
async function loadList() {
  const saved = await (await caches.open(META)).match(listKey);
  if (saved) try { return check(await saved.json()); } catch { }
  return check(await (await fetch(BASE + "contents.json")).json());
}
const saved = async id => (await caches.open(PDFS)).match(pdfKey(id));
const day = t => new Date(+t).toLocaleString("ja-JP", { month: "numeric", day: "numeric", hour: "numeric", minute: "2-digit" });

// 分類名と順番は作品一覧とともに更新。開閉状態は安定した分類 ID で保存する。
const groupOf = w => groupForWork(w, groups);
async function home() {
  const opened = store.get("groups") || {}, total = {}, rows = await Promise.all(works.map(async w => {
    const li = document.createElement("li"), b = document.createElement("button"), s = document.createElement("small"), r = await saved(w.id), n = await store2.count(w.id).catch(() => 0);
    b.textContent = w.title; s.textContent = r ? `${r.headers.get("x-from") === "file" ? "端末から取り込み" : "取得"} ${day(r.headers.get("x-time"))}` : "未取得"; if (n) s.textContent += `　💬${n}`; total[groupOf(w)] = (total[groupOf(w)] || 0) + n;
    b.append(s); b.onclick = () => { location.hash = w.id; }; li.append(b); return li;
  }));
  $("works").replaceChildren(...groups.flatMap(([tag, name]) => {
    const list = rows.filter((_, i) => groupOf(works[i]) === tag); if (!list.length) return [];
    const d = document.createElement("details"), h = document.createElement("summary"), c = document.createElement("small"), ul = document.createElement("ul");
    d.dataset.tag = tag; d.open = opened[tag] ?? tag === "content"; h.textContent = name; c.textContent = `${total[tag] ? `💬${total[tag]}　` : ""}${list.length}件`;
    d.ontoggle = () => { const g = store.get("groups") || {}; if (d.isConnected && g[tag] !== d.open) store.set("groups", { ...g, [tag]: d.open }); };
    h.append(c); ul.append(...list); d.append(h, ul); return [d];
  }));
}
// git がファイルの中身に付ける番号。GitHub の一覧と比べれば、PDF を受け取らずに同じ中身か分かる
async function blobSha(buf) {
  const h = new TextEncoder().encode(`blob ${buf.byteLength}\0`), b = new Uint8Array(h.length + buf.byteLength); b.set(h); b.set(new Uint8Array(buf), h.length);
  return [...new Uint8Array(await crypto.subtle.digest("SHA-1", b))].map(x => x.toString(16).padStart(2, "0")).join("");
}
const filePath = w => [w.directory, w.pdf].join("/").split("/").filter(Boolean).join("/"), repoKey = w => w.repository + "@" + w.branch;
// リポジトリごとに1回の通信で、全ファイルの番号を受け取る。受け取れないリポジトリは含めない（1件ずつの確認に戻る）
async function remoteShas(list) {
  const out = new Map();
  await Promise.all([...new Map(list.map(w => [repoKey(w), w])).values()].map(async w => {
    try {
      const r = await fetch(`https://api.github.com/repos/${w.repository}/git/trees/${encodeURIComponent(w.branch)}?recursive=1`, { cache: "no-store", credentials: "omit", redirect: "error", referrerPolicy: "no-referrer", signal: AbortSignal.timeout(20000), headers: { Accept: "application/vnd.github+json", ...(keyOf() ? { Authorization: "Bearer " + keyOf() } : {}) } });
      if (r.ok) out.set(repoKey(w), new Map((await r.json()).tree.map(f => [f.path, f.sha])));
    } catch { }
  }));
  return out;
}
async function unchanged(w, shas) { // 保存済みの PDF が GitHub と同じ中身なら true
  const want = shas.get(repoKey(w))?.get(filePath(w)), old = want && await saved(w.id);
  if (!old || old.headers.get("x-from") !== "github") return false;
  const have = old.headers.get("x-sha"); if (have) return have === want;
  const buf = await old.arrayBuffer(); if (await blobSha(buf) !== want) return false; // 1.6.1 までに保存した PDF には番号がない。端末内で計算し、次からのために残す
  await keep(w.id, buf, "github", old.headers.get("x-etag") || "", old.headers.get("x-time")); return true;
}
async function keep(id, buf, from, etag = "", time = Date.now()) {
  if (!new TextDecoder("latin1").decode(buf.slice(0, 1024)).includes("%PDF-")) throw new Error("PDF ではないファイルでした");
  await (await caches.open(PDFS)).put(pdfKey(id), new Response(buf, { headers: { "Content-Type": "application/pdf", "x-time": String(time), "x-from": from, "x-etag": etag, "x-sha": await blobSha(buf) } }));
  navigator.storage?.persist?.();
}
// 戻り値: "new"（取り込んだ）・"same"（変更なし）・"private"（公開されていない）
async function pull(w) {
  const old = await saved(w.id), was = old?.headers.get("x-from") === "github" ? old.headers.get("x-etag") || "" : "";
  const known = was && keyOf(); // 前に鍵で取得した作品。公開の場所を先に探さない
  const path = [w.repository, w.branch, w.directory, w.pdf].join("/").split("/").filter(Boolean).map(encodeURIComponent).join("/");
  const r = known ? null : await fetch("https://raw.githubusercontent.com/" + path, { cache: "no-cache", credentials: "omit" });
  const hidden = known || r.status === 404 && w.repository.startsWith(OWNER + "/");
  if (!known && r.status === 404 && !(hidden && keyOf())) return "private";
  if (!hidden && !r.ok) throw new Error("GitHub から取得できませんでした（" + r.status + "）");
  const p = hidden ? await pullPrivate(w, was) : r; if (p.status === 304) return "same"; // 変わっていなければ PDF は届かない
  const etag = p.headers.get("etag") || "", buf = await p.arrayBuffer();
  if (old && old.headers.get("x-from") === "github") {
    const a = new Uint8Array(await old.arrayBuffer()), b = new Uint8Array(buf);
    if (a.length === b.length && a.every((x, i) => x === b[i])) { if (etag !== was) await keep(w.id, buf, "github", etag, old.headers.get("x-time")); return "same"; }
  }
  await keep(w.id, buf, "github", etag); return "new";
}
// 非公開の作品を読むための鍵（読み取り専用のトークン）。端末内だけに置き、api.github.com 以外へ送らない
const OWNER = "growupkuriyama-hub", keyOf = () => store.get("key") || "";
async function pullPrivate(w, etag = "") {
  const path = [w.directory, w.pdf].join("/").split("/").filter(Boolean).map(encodeURIComponent).join("/");
  const r = await fetch(`https://api.github.com/repos/${w.repository}/contents/${path}?ref=${encodeURIComponent(w.branch)}`, { cache: "no-store", credentials: "omit", redirect: "error", referrerPolicy: "no-referrer", headers: { Accept: "application/vnd.github.raw+json", Authorization: "Bearer " + keyOf(), ...(etag ? { "If-None-Match": etag } : {}) } });
  if (r.status === 304) return r;
  if (r.status === 401) throw Object.assign(new Error("鍵が正しくないか、期限が切れています。新しい鍵を登録してください。"), { key: true, bad: true });
  if (r.status === 404 || r.status === 403) throw Object.assign(new Error("この鍵では PDF を読めませんでした。鍵を作るときに「" + w.repository.split("/")[1] + "」を選んだか、PDF が GitHub にあるかをご確認ください。"), { key: true });
  if (!r.ok) throw new Error("GitHub から取得できませんでした（" + r.status + "）");
  return r;
}
// コメントを送る鍵。書き込めるのはコメント専用リポジトリだけ。読む鍵とは分ける
const ckeyOf = () => store.get("ckey") || "";
const KEYS = {
  read: { at: "key", name: "非公開の作品を読む鍵", repo: "Research-Library", token: "KuriTexWork Android", about: "Research-Library の PDF を携帯で読む（読み取り専用）", note: "" },
  write: { at: "ckey", name: "コメントを同期する鍵", repo: "KuriTexWork-Comments", token: "KuriTexWork Comments", about: "携帯で書いたコメントを同期する（コメント専用リポジトリだけに書き込む）", note: "この鍵で書き込めるのは、コメント専用のリポジトリだけです。" },
};
function askKey(err = "", kind = "read") { // 戻り値: "saved"・"deleted"・null
  return new Promise(res => {
    const d = $("kdlg"), K = KEYS[kind]; let v = null; $("kname").textContent = K.name; $("krepo").textContent = K.repo; $("knote").textContent = K.note;
    $("make").href = "https://github.com/settings/personal-access-tokens/new?" + new URLSearchParams({ name: K.token, description: K.about, target_name: OWNER, expires_in: "365", contents: kind });
    $("kval").value = ""; $("kerr").textContent = err; $("kdel").hidden = !store.get(K.at);
    $("ksave").onclick = async () => {
      const k = $("kval").value.trim();
      if (!/^github_pat_\w{20,}$/.test(k)) { $("kerr").textContent = /^gh[a-z]_/.test(k) ? "これは権限の広い旧式の鍵です。上のリンクから作った「github_pat_」で始まる鍵を貼ってください。" : "「github_pat_」で始まる文字列を、そのまま全部貼ってください。"; return; }
      if (kind === "write") { // 強すぎる鍵・届かない鍵は登録しない
        $("ksave").disabled = true; $("kerr").textContent = "確認しています…";
        const bad = await store2.checkKey(k).catch(reason); $("ksave").disabled = false;
        if (bad || !d.open) return void ($("kerr").textContent = bad || "");
      }
      store.set(K.at, k); v = "saved"; d.close();
    };
    $("kdel").onclick = () => { try { localStorage.removeItem("ktw-" + K.at); } catch { } v = "deleted"; d.close(); };
    $("kcancel").onclick = () => d.close();
    d.onclose = () => { $("kval").value = ""; if (v === "saved" && !store.get(K.at)) { v = null; toast("この端末に保存できませんでした"); } res(v); };
    d.showModal();
  });
}
$("key").onclick = async () => { const kind = await ask("どちらの鍵を登録・変更しますか？", [["非公開の作品を読む鍵", "read"], ["コメントを同期する鍵", "write"], ["やめる", null]]); if (!kind) return; const v = await askKey("", kind); if (v) toast(v === "saved" ? "鍵を登録しました" : "鍵を消しました"); };
const choose = () => new Promise(res => { const f = $("file"); f.value = ""; f.onchange = () => res(f.files[0] || null); f.oncancel = () => res(null); f.click(); });
async function importFile(w) {
  const a = await ask(`「${w.title}」は非公開です。\n鍵を1回登録すると、次からは自動で取得します。`, [["鍵を登録する", 1], ["端末に保存した PDF を選ぶ", 2], ["やめる", 0]]);
  if (!a) return false;
  if (a === 1) return await askKey() === "saved" && fetchWithKey(w);
  const f = await choose(); if (!f) return false;
  await keep(w.id, await f.arrayBuffer(), "file"); return true;
}
async function fetchWithKey(w) { // 鍵が合わないときは、その場で入れ直せるようにする
  for (;;) try { toast("PDF を取得しています…"); return await pull(w) !== "private"; }
  catch (e) { if (!e.key) throw e; $("toast").hidden = true; if (await askKey(e.message) !== "saved") return false; }
}
async function render(w) { const r = await saved(w.id); if (r && open === w) await pane.open(new Uint8Array(await r.arrayBuffer()), store.get("pos-" + w.id)); }

async function route() {
  flush(); for (const d of [$("dlg"), $("kdlg")]) if (d.open) d.close();
  const w = works.find(x => x.id === location.hash.slice(1));
  notes.detach(); pane.close(); if (notes.isOpen) notes.toggle(false, true); open = w || null; notes.open(w?.id || "").catch(e => toast(reason(e))); $("findbar").hidden = true; $("count").textContent = "";
  $("home").hidden = !!w; $("view").hidden = !w; document.title = w ? w.title + " - KuriTexWork" : "KuriTexWork";
  if (!w) return home();
  $("title").textContent = w.title; $("page").textContent = "–";
  try {
    if (!await saved(w.id)) { toast("PDF を取得しています…"); const s = await pull(w); $("toast").hidden = true; if (s === "private" && open === w && !await importFile(w)) { if (open === w) leave(); return; } }
    await render(w);
  } catch (e) { $("toast").hidden = true; if (open === w && e.key) { if (await askKey(e.message) === "saved" && open === w) return route(); if (open === w) leave(); } else if (open === w) { await ask(reason(e), [["閉じる", 0]]); if (open === w) leave(); } }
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
  } catch (e) { $("toast").hidden = true; if (e.key) { if (await askKey(e.message) === "saved") toast("鍵を登録しました。もう一度「ファイル更新✨」を押してください"); } else await ask(reason(e) + "\n表示中の PDF はそのままです。", [["閉じる", 0]]); }
  finally { busy = false; $("refresh").disabled = false; }
};
// 「PDFを送る」: 表示中の PDF を Android の共有画面へ渡す。送り先は本人がそこで選び、アプリからは何も送信しない
// KuriLine の画面（WebView）では、embed-share.js が同じ働きをする
const fileName = t => (t.normalize("NFC").replace(/[\\/:*?"<>|\x00-\x1f]/g, "_").replace(/#/g, "＃").replace(/%/g, "％").replace(/^[.\s]+/, "").slice(0, 60).trim() || "KuriTexWork") + ".pdf";
$("send").hidden = !navigator.canShare?.({ files: [new File(["%PDF-"], "a.pdf", { type: "application/pdf" })] });
$("send").onclick = async () => {
  const w = open, r = w && await saved(w.id); if (!r) return void toast("PDF を取得してから、もう一度押してください");
  const f = new File([await r.arrayBuffer()], fileName(w.title), { type: "application/pdf" });
  for (;;) try { return await navigator.share({ files: [f] }); }
  catch (e) {
    if (e.name === "AbortError" || e.name === "InvalidStateError") return; // 送るのをやめた・すでに共有画面が開いている
    const a = await ask("共有画面を開けませんでした。\n端末に保存すると、LINE やメールから添付できます。", [["もう一度", 1], ["端末に保存する", 2], ["やめる", 0]]);
    if (a === 2) { const l = document.createElement("a"), u = URL.createObjectURL(f); l.href = u; l.download = f.name; l.click(); setTimeout(() => URL.revokeObjectURL(u), 60000); }
    if (a !== 1) return;
  }
};
// 「全刷新」: 作品一覧と全作品の PDF を GitHub の最新版にそろえる（受け取るだけ）。コメント・読んだ位置・アプリ本体には触れない
const lock = on => { busy = on; for (const k of ["renew", "grow"]) $(k).disabled = on; };
async function renewAll() { // 戻り値: 鍵を登録し直して、もう一度行うなら true
  toast("作品一覧を確認しています…");
  const r = await fetch(LIST, { cache: "no-cache", credentials: "omit" }); if (!r.ok) throw new Error("作品一覧を取得できませんでした（" + r.status + "）");
  const j = await r.json(), next = check(j);
  if (changedList(next)) { await cacheList(j, next); await home(); }
  const shas = await remoteShas(works), queue = [...works], all = queue.length, fresh = [], hidden = [], failed = []; let done = 0, stop = null;
  await Promise.all(Array.from({ length: 4 }, async () => {
    for (let w; !stop && (w = queue.shift());) {
      try { const s = await unchanged(w, shas) ? "same" : await pull(w); if (s === "new") fresh.push(w); else if (s === "private") hidden.push(w); }
      catch (e) { if (e.bad || e instanceof TypeError) stop ||= e; else failed.push(`・${w.title}`); }
      if (!stop) toast(`全刷新 ${++done} / ${all}`);
    }
  }));
  $("toast").hidden = true; if (fresh.length) await home();
  if (open && fresh.some(w => w.id === open.id)) { flush(); await render(open); }
  if (stop?.bad) return await askKey(stop.message) === "saved";
  if (stop) throw new Error(`${reason(stop)}\n${done} / ${all} 件まで確認しました。残りは前のままです。`);
  const sum = fresh.length ? `${fresh.length}件の PDF を新しくしました` : "すべて最新です";
  if (failed.length) await ask(`${fresh.length}件の PDF を新しくしました。\n次の${failed.length}件は取得できず、前のままです。\n${failed.join("\n")}`, [["閉じる", 0]]);
  else if (hidden.length) return !!await ask(`公開の作品は最新です（新しくした PDF ${fresh.length}件）。\n非公開の${hidden.length}件には鍵が必要です。`, [["鍵を登録する", 1], ["閉じる", 0]]) && await askKey() === "saved";
  else toast(sum);
  return false;
}
$("renew").onclick = async () => {
  if (busy) return; lock(true);
  try { while (await renewAll()); } catch (e) { $("toast").hidden = true; await ask(reason(e), [["閉じる", 0]]); }
  finally { lock(false); }
};
// 「GrowUp🌱」: アプリ本体と作品一覧だけを更新する。保存済みの PDF と読んだ位置には触れない
$("grow").onclick = async () => {
  if (busy) return; lock(true);
  try {
    toast("新しい版を確認しています…");
    const cur = (await current())?.version || VERSION, v = await latest(), up = newer(v.version, cur);
    const r = await fetch(LIST, { cache: "no-cache", credentials: "omit" }); if (!r.ok) throw new Error("作品一覧を取得できませんでした（" + r.status + "）");
    const j = await r.json(), next = check(j), changed = changedList(next);
    $("toast").hidden = true;
    if (!up && !changed) { await ask(`最新版です（${cur}）。`, [["閉じる", 0]]); return; }
    const notes = [];
    if (up) notes.push(`新しい版 ${v.version} があります（今の版 ${cur}）。`, ...(v.notes || []).map(n => "・" + n));
    if (changed) { const add = next.works.filter(n => !works.some(w => w.id === n.id)); notes.push(add.length ? "追加される作品: " + add.map(a => a.title).join("、") : "作品一覧が変更されています。"); }
    if (!await ask(notes.join("\n") + "\n\n保存済みの PDF と読んだ位置はそのまま残ります。", [["更新する", 1], ["あとで", 0]])) return;
    if (up) await install(v, (a, b) => toast(`取得と検証 ${a} / ${b}`));
    if (changed) await (await caches.open(META)).put(listKey, Response.json(j));
    if (up) { store.set("updated", v.version); location.reload(); return; }
    adoptList(next); await home(); toast("作品一覧・分類を更新しました");
  } catch (e) { $("toast").hidden = true; await ask(reason(e) + "\n今の版のまま、何も変えていません。", [["閉じる", 0]]); }
  finally { lock(false); }
};
$("plus").onclick = () => pane.zoom(1.25); $("minus").onclick = () => pane.zoom(.8); $("fit").onclick = () => pane.fit();
$("page").onclick = () => { const n = parseInt(prompt("移動先のページ番号") || "", 10), all = pane.cur?.viewer.pagesCount; if (n >= 1 && n <= all) pane.goto(n); };
$("find").onclick = () => { $("findbar").hidden = false; $("q").focus(); };
$("fclose").onclick = () => { $("findbar").hidden = true; $("count").textContent = ""; pane.endFind(); };
let last = ""; const search = back => { const q = $("q").value.trim(); if (!q) return; pane.find(q, q === last && !!$("count").textContent, back); last = q; };
$("q").onkeydown = e => { if (e.key === "Enter" && !e.isComposing) { search(false); $("q").blur(); } };
$("next").onclick = () => search(false); $("prev").onclick = () => search(true);

$("ver").textContent = VERSION;
adoptList(await loadList());
await route();
if (store.get("updated") === VERSION) { store.set("updated", null); toast(`${VERSION} に更新しました`); }
if (EMBED) await embedded(); else navigator.serviceWorker?.register("sw.js").catch(() => { });
// KuriLine に組み込んだときだけ動く。プログラムは APK と一緒に入れ替わるので、ここでは作品一覧だけを新しくする
async function embedded() {
  const p = document.createElement("p"), k = await fetch(BASE + "kuriline.json").then(r => r.json()).catch(() => null);
  if (k) { p.id = "shell"; p.textContent = `KuriLine v${k.version}　${k.notes[0] || ""}`; $("home").prepend(p); }
  const renew = async () => {
    try {
      const r = await fetch(LIST, { cache: "no-cache", credentials: "omit" }); if (!r.ok) return;
      const j = await r.json(), next = check(j); if (!changedList(next)) return;
      await cacheList(j, next);
      if (!open) { await home(); toast("作品一覧・分類を新しくしました"); }
    } catch { } // 通信できないときは、保存済みの一覧のまま使う
  };
  addEventListener("online", renew); await renew();
}
