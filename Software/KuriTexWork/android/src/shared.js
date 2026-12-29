// 画面と sw.js の両方で使う、版の保存と検証
export const META = "kuritexwork-meta", APP = "kuritexwork-app-", BASE = new URL("./", self.location.href).href;
const PTR = BASE + "__current";
export async function current() {
  const r = await (await caches.open(META)).match(PTR);
  return r ? r.json() : null; // { version, cache }
}
export async function latest() {
  const r = await fetch(BASE + "version.json", { cache: "no-store" });
  if (!r.ok) throw new Error("更新情報を取得できませんでした（" + r.status + "）");
  const v = await r.json();
  if (!/^\d+\.\d+\.\d+$/.test(v.version) || !v.files?.["index.html"]) throw new Error("更新情報の形式が正しくありません");
  return v;
}
// 全ファイルを新しい置き場所へ取得し、SHA-256 が全部合ったときだけ切り替える。途中で失敗すれば今の版のまま
export async function install(v, tick = () => {}) {
  const name = APP + v.version + "-" + Date.now(), old = await current(), names = Object.keys(v.files);
  try {
    const c = await caches.open(name);
    let done = 0;
    const work = async () => {
      for (let f; (f = names.shift());) {
        const r = await fetch(BASE + f + "?fresh=" + v.version + "-" + v.files[f].slice(0, 8), { cache: "no-store" });
        if (!r.ok) throw new Error(f + " を取得できませんでした（" + r.status + "）");
        const b = await r.arrayBuffer(), h = [...new Uint8Array(await crypto.subtle.digest("SHA-256", b))].map(x => x.toString(16).padStart(2, "0")).join("");
        if (h !== v.files[f]) throw new Error(f + " の検証に失敗しました。公開直後の場合は、数分待ってからもう一度お試しください");
        await c.put(BASE + f, new Response(b, { headers: { "Content-Type": r.headers.get("Content-Type") || "application/octet-stream" } }));
        tick(++done, Object.keys(v.files).length);
      }
    };
    await Promise.all(Array.from({ length: 6 }, work));
    await (await caches.open(META)).put(PTR, Response.json({ version: v.version, cache: name }));
  } catch (e) { names.length = 0; await caches.delete(name); throw e; }
  for (const k of await caches.keys()) if (k.startsWith(APP) && k !== name && k !== old?.cache) await caches.delete(k);
}
export const newer = (a, b) => { const x = a.split(".").map(Number), y = b.split(".").map(Number); for (let i = 0; i < 3; i++) if (x[i] !== y[i]) return x[i] > y[i]; return false; };
