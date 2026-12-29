// コメントのデータ。スマホ版と PC 版で同じものを使う（PC の補助プログラム側は src/host/notes.go に同じ規則がある）
//
// 1コメント＝1ファイル。書いた版は消さずに足していき、統合は「両方の版の和」を取るだけなので、
// スマホと PC で同時に書いても、どの順に同期しても、同じ結果になり、文章が失われない。
// 日時は ISO 8601（UTC）の文字列。文字列の大小がそのまま新旧になる
export const REPO = "growupkuriyama-hub/KuriTexWork-Comments", BRANCH = "main", DIR = "comments";
export const reId = /^[a-z0-9][a-z0-9-]{7,39}$/, reWork = /^[a-z0-9][a-z0-9_-]{0,63}$/;
const cmp = (a, b) => a < b ? -1 : a > b ? 1 : 0;
export const strip = s => s.replace(/\s/g, "");
export const cut = (s, n) => Array.from(s).slice(0, n).join("").toWellFormed(); // 絵文字や数式の文字を途中で切らない
const tail = (s, n) => Array.from(s).slice(-n).join("").toWellFormed();
const flag = f => ({ v: !!f?.v, at: String(f?.at || "") });
const flags = (a, b) => a.at === b.at ? { v: a.v || b.v, at: a.at } : a.at > b.at ? a : b;

const post = p => ({
  id: String(p.id), by: String(p.by || ""), at: String(p.at || ""), deleted: flag(p.deleted),
  versions: p.versions.map(v => ({ at: String(v.at), text: String(v.text) })).sort((a, b) => cmp(a.at, b.at) || cmp(a.text, b.text)),
});
/** 決まった形にそろえる。読めない内容なら例外 */
export function normal(d) {
  if (d?.v !== 1 || !reId.test(d.id) || !reWork.test(d.work) || !["text", "point", "page", "work"].includes(d.anchor?.kind) || !d.posts?.length || d.posts.some(p => !p.id || !p.versions?.length)) throw new Error("コメントの形式が正しくありません");
  const a = d.anchor, anchor = { kind: a.kind };
  if (a.kind !== "work") anchor.page = Math.max(1, Math.trunc(+a.page) || 1);
  if (a.kind === "text") Object.assign(anchor, { y: +a.y || 0, quote: String(a.quote || ""), pre: String(a.pre || ""), post: String(a.post || "") });
  // 点: ページ内の割合（x, y）と、その下の文字。PDF が変わったら文字で探し直す
  if (a.kind === "point") Object.assign(anchor, { x: +a.x || 0, y: +a.y || 0, quote: String(a.quote || ""), pre: String(a.pre || ""), post: String(a.post || "") });
  return { v: 1, id: d.id, work: d.work, anchor, posts: d.posts.map(post).sort((x, y) => cmp(x.at, y.at) || cmp(x.id, y.id)), resolved: flag(d.resolved), deleted: flag(d.deleted) };
}
/** b（GitHub 側・保存済みの側）に a を合わせる */
export function merge(a, b) {
  a = normal(a); b = normal(b);
  const posts = new Map(b.posts.map(p => [p.id, p]));
  for (const p of a.posts) {
    const q = posts.get(p.id);
    if (!q) { posts.set(p.id, p); continue; }
    const vs = new Map([...q.versions, ...p.versions].map(v => [v.at + "\n" + v.text, v]));
    posts.set(p.id, { ...q, deleted: flags(p.deleted, q.deleted), versions: [...vs.values()] });
  }
  return normal({ ...b, posts: [...posts.values()], resolved: flags(a.resolved, b.resolved), deleted: flags(a.deleted, b.deleted) });
}
export const same = (a, b) => JSON.stringify(normal(a)) === JSON.stringify(normal(b));
export const textOf = p => p.versions.at(-1).text;

const rand = () => Array.from(crypto.getRandomValues(new Uint8Array(5)), x => x.toString(16).padStart(2, "0")).join("");
/** 端末の時計がずれていても、今見えているものより必ず新しい日時にする */
export const after = (seen, now = Date.now()) => new Date(Math.max(now, seen ? Date.parse(seen) + 1 : 0)).toISOString();
const newPost = (text, by, at = after()) => ({ id: rand(), by, at, versions: [{ at, text }] });
export const create = (work, anchor, text, by) => normal({ v: 1, id: Date.now().toString(36) + "-" + rand(), work, anchor, posts: [newPost(text, by)] });
export const reply = (d, text, by) => normal({ ...d, posts: [...d.posts, newPost(text, by, after(d.posts.at(-1).at))] });
const edited = (d, id, f) => normal({ ...d, posts: d.posts.map(p => p.id === id ? { ...p, ...f(p) } : p) });
export const edit = (d, id, text) => edited(d, id, p => ({ versions: [...p.versions, { at: after(p.versions.at(-1).at), text }] }));
export const removePost = (d, id) => edited(d, id, p => ({ deleted: { v: true, at: after(p.deleted.at) } }));
export const setFlag = (d, k, v) => normal({ ...d, [k]: { v, at: after(d[k].at) } });

// ---------- 位置 ----------
export const textAnchor = (page, y, quote, before, behind) => ({ kind: "text", page, y: Math.round(y * 1000) / 1000, quote: cut(quote, 1500), pre: tail(strip(before), 24), post: cut(strip(behind), 24) });

export const pointAnchor = (page, x, y, quote, before, behind) => ({ ...textAnchor(page, y, quote, before, behind), kind: "point", x: Math.round(x * 1000) / 1000 });

function near(a, hay, from, to) { // 前後の文字が何文字合うか
  let n = 0, m = 0;
  while (n < a.pre.length && hay[from - 1 - n] === a.pre[a.pre.length - 1 - n]) n++;
  while (m < a.post.length && hay[to + m] === a.post[m]) m++;
  return n + m;
}
/** hay（1ページ分の文字。空白なし）の中で、選んだ文章の場所を探す。part は一部だけ見つかったこと */
export function findQuote(a, hay) {
  const q = strip(a.quote), n = q.length;
  if (!n) return null;
  const search = s => {
    let best = null;
    for (let i = hay.indexOf(s); i >= 0; i = hay.indexOf(s, i + 1)) { const score = near(a, hay, i, i + s.length); if (!best || score > best.score) best = { from: i, to: i + s.length, score }; }
    return best;
  };
  const hit = search(q);
  if (hit) return hit;
  if (n >= 16) for (const s of [q.slice(0, n >> 1), q.slice(n >> 1)]) { const h = search(s); if (h) return { ...h, part: true }; }
  return null;
}
/** 全ページから探す。まず元のページ、なければ近いページから順に見て、前後の文字がいちばん合う所を選ぶ */
export async function locateAnchor(a, pages, textOfPage) {
  const own = a.page <= pages ? findQuote(a, await textOfPage(a.page)) : null, ctx = Math.min(8, a.pre.length + a.post.length);
  if (own && !own.part && own.score >= ctx) return { page: a.page, ...own };
  const all = own ? [{ page: a.page, ...own }] : [];
  for (let d = 1; d < pages + a.page; d++) for (const p of [a.page + d, a.page - d]) {
    if (p < 1 || p > pages) continue;
    const h = findQuote(a, await textOfPage(p));
    if (h && !h.part && h.score >= ctx && !(own && !own.part)) return { page: p, ...h };
    if (h) all.push({ page: p, ...h });
  }
  // 短い語は、前後も合わなければ別の場所とみなす
  const ok = all.filter(h => h.page === a.page && !h.part || strip(a.quote).length >= 10 || h.score >= Math.min(4, ctx));
  const rank = h => [h.part ? 0 : 1, h.score, -Math.abs(h.page - a.page)];
  return ok.sort((x, y) => { const p = rank(x), q = rank(y); return q[0] - p[0] || q[1] - p[1] || q[2] - p[2]; })[0] || null;
}
