// コメントの保存（IndexedDB）と GitHub との同期。書き込み先はコメント専用リポジトリだけ
import { BRANCH, DIR, REPO, merge, normal, reId, reWork, same } from "../../src/common/notes-model.js";
let dbp;
const db = () => dbp ||= new Promise((ok, ng) => {
  const q = indexedDB.open("kuritexwork-notes", 1);
  q.onupgradeneeded = () => q.result.createObjectStore("notes").createIndex("work", "doc.work");
  q.onsuccess = () => ok(q.result); q.onerror = () => { dbp = null; ng(q.error); };
});
// 1つの取引の中で読んで書く。別のタブや同期と重なっても、書いたものを失わない
async function tx(mode, f) {
  const t = (await db()).transaction("notes", mode), s = t.objectStore("notes");
  return new Promise((ok, ng) => { let r; t.oncomplete = () => ok(r); t.onerror = t.onabort = () => ng(t.error || new Error("この端末に保存できませんでした")); f(s, v => { r = v; }); });
}
const keyOf = d => d.work + "/" + d.id;
const update = (key, f) => tx("readwrite", (s, done) => { const q = s.get(key); q.onsuccess = () => { const v = f(q.result); if (v) s.put(v, key); done(v); }; });
export const list = work => tx("readonly", (s, done) => { const q = s.index("work").getAll(work); q.onsuccess = () => done(q.result.map(x => x.doc)); });
export const count = async work => (await list(work)).filter(d => !d.deleted.v && !d.resolved.v).length;
/** 1件: { doc, sha（GitHub にある版）, dirty（未送信） } */
export async function put(doc) {
  const v = await update(keyOf(doc), old => ({ doc: old ? merge(doc, old.doc) : normal(doc), sha: old?.sha || "", dirty: true }));
  navigator.storage?.persist?.();
  return v.doc;
}

const api = (path, key, opt = {}) => fetch(`https://api.github.com/repos/${path}`, { cache: "no-store", credentials: "omit", redirect: "error", referrerPolicy: "no-referrer", ...opt, headers: { Accept: "application/vnd.github+json", ...opt.headers, Authorization: "Bearer " + key } });
function explain(r) {
  if (r.status === 401) return new Error("コメントの鍵が正しくないか、期限が切れています。新しい鍵を登録してください。");
  if (r.status === 403 || r.status === 404) return new Error("この鍵ではコメントを読み書きできません。KuriTexWork-Comments を選び、Contents を「Read and write」にした鍵を登録してください。");
  return new Error("GitHub と同期できませんでした（" + r.status + "）");
}
/** 登録前の確認。問題があれば、その説明を返す */
export async function checkKey(key) {
  const r = await api(REPO, key); if (!r.ok) return explain(r).message;
  const wide = await api("growupkuriyama-hub/Research-Library", key);
  return wide.ok ? "この鍵は Research-Library にも届きます。「Only select repositories」で KuriTexWork-Comments だけを選んだ鍵を作ってください。" : "";
}
const b64 = s => { const b = new TextEncoder().encode(s); let t = ""; for (let i = 0; i < b.length; i += 8192) t += String.fromCharCode(...b.subarray(i, i + 8192)); return btoa(t); };

let running = null, again = false;
export function sync(key) { // 同期中に頼まれたら、終わってからもう一度だけ行う
  if (running) { again = true; return running; }
  return running = (async () => { try { do { again = false; await navigator.locks.request("ktw-notes", () => once(key)); } while (again); } finally { running = null; } })();
}
async function once(key) {
  for (let n = 1; ; n++) {
    const r = await api(`${REPO}/git/trees/${BRANCH}?recursive=1`, key); if (!r.ok) throw explain(r);
    const tree = await r.json(), there = new Map(); if (tree.truncated) throw new Error("コメントが多すぎて、一覧を取得できませんでした");
    for (const e of tree.tree) { const m = /^comments\/([^/]+)\/([^/]+)\.json$/.exec(e.path); if (e.type === "blob" && m && reWork.test(m[1]) && reId.test(m[2])) there.set(m[1] + "/" + m[2], e.sha); }
    const all = new Map(await tx("readonly", (s, done) => { const k = s.getAllKeys(), v = s.getAll(); v.onsuccess = () => done(k.result.map((x, i) => [x, v.result[i]])); }));
    const news = [...there].filter(([k, sha]) => all.get(k)?.sha !== sha);
    await Promise.all(Array.from({ length: 6 }, async () => {
      for (let e; (e = news.shift());) {
        const [k, sha] = e, b = await api(`${REPO}/git/blobs/${sha}`, key, { headers: { Accept: "application/vnd.github.raw+json" } }); if (!b.ok) throw explain(b);
        let doc; try { doc = normal(JSON.parse(await b.text())); if (keyOf(doc) !== k) continue; } catch { continue; } // 読めないファイルには触れない
        await update(k, old => { const m = old ? merge(old.doc, doc) : doc; return { doc: m, sha, dirty: !same(m, doc) }; });
      }
    }));
    let stale = false;
    const dirty = await tx("readonly", (s, done) => { const v = s.getAll(); v.onsuccess = () => done(v.result.filter(x => x.dirty)); });
    for (const { doc } of dirty) {
      const k = keyOf(doc), sha = there.get(k);
      const w = await api(`${REPO}/contents/${DIR}/${k}.json`, key, { method: "PUT", body: JSON.stringify({ message: `コメント: ${doc.work}（スマホ）`, branch: BRANCH, content: b64(JSON.stringify(doc, null, 1) + "\n"), ...(sha ? { sha } : {}) }) });
      if (w.status === 409 || w.status === 422) { stale = true; continue; } // 直前に PC 側が進んだ。取り直して合わせる
      if (!w.ok) throw explain(w);
      const at = (await w.json()).content.sha;
      await update(k, old => ({ doc: old.doc, sha: at, dirty: !same(old.doc, doc) })); // 送信中に書き足した分は、次に送る
    }
    if (!stale) return;
    if (n >= 5) throw new Error("ほかの端末と同時に更新されています。少し待って「同期」を押してください。");
  }
}
