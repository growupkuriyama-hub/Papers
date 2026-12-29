// 保存済みの版を返すだけ。新しい版への切り替えは「GrowUp🌱」を押したときにだけ行う
import { BASE, current, install, latest } from "./shared.js";
self.addEventListener("install", e => e.waitUntil((async () => { if (!await current()) await install(await latest()); await self.skipWaiting(); })()));
self.addEventListener("activate", e => e.waitUntil(self.clients.claim()));
self.addEventListener("fetch", e => {
  const u = new URL(e.request.url), url = u.origin + u.pathname;
  if (e.request.method !== "GET" || !url.startsWith(BASE) || url === BASE + "version.json" || u.searchParams.has("fresh")) return; // fresh 付きは更新用の取得なので、保存済みの古いファイルを返さない
  e.respondWith((async () => {
    const cur = await current(), key = url === BASE ? BASE + "index.html" : url;
    return (cur && await (await caches.open(cur.cache)).match(key)) || fetch(e.request);
  })());
});
