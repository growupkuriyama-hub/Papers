// Android 版の動作試験（Chromium のスマートフォン模擬）: node test.mjs [画面写真の保存先]
// 要 playwright。GitHub への通信は手元のファイルで代用する
import { createServer } from "node:http";
import { execFileSync } from "node:child_process";
import { existsSync, readFileSync, rmSync } from "node:fs";
import { createRequire } from "node:module";
import { createHash } from "node:crypto";
import assert from "node:assert/strict";
const { chromium, devices } = createRequire(import.meta.url)(process.env.PLAYWRIGHT || "playwright");
const shots = process.argv[2], repo = "../../../", types = { html: "text/html", js: "text/javascript", mjs: "text/javascript", css: "text/css", json: "application/json", png: "image/png", wasm: "application/wasm", webmanifest: "application/manifest+json" };
const VER = JSON.parse(readFileSync("release.json")).version; let root = "site", corrupt = "";
execFileSync("node", ["build.mjs"], { env: { ...process.env, OUT: "node_modules/.site2", VERSION: "9.9.9" } });
const srv = createServer((q, s) => {
  let p = decodeURIComponent(q.url.split("?")[0]).replace("/KuriTexWork/", "/"); if (p === "/") p = "/index.html";
  if (!existsSync(root + p)) return s.writeHead(404).end();
  s.writeHead(200, { "Content-Type": types[p.split(".").pop()] || "application/octet-stream" }); s.end(p === "/" + corrupt ? "broken" : readFileSync(root + p));
}).listen(0);
const url = `http://localhost:${srv.address().port}/KuriTexWork/`;
const br = await chromium.launch(), ctx = await br.newContext({ ...devices["Pixel 7"], locale: "ja-JP" }), errors = [];
let list = readFileSync("../config/contents.json"), swap = null, down = false, raws = 0, trees = 0, noTree = false;
const PRIV = process.env.PRIVATE_PDF || repo + "misc/grammar-derivative/main.pdf", gitSha = f => { const b = readFileSync(f); return createHash("sha1").update(`blob ${b.length}\0`).update(b).digest("hex"); };
await ctx.route("https://raw.githubusercontent.com/**", r => {
  if (down) return r.abort();
  const p = decodeURIComponent(new URL(r.request().url()).pathname).split("/").slice(4).join("/"), h = { "access-control-allow-origin": "*" };
  if (!p.endsWith("config/contents.json")) raws++;
  if (p.endsWith("config/contents.json")) return r.fulfill({ body: list, headers: h });
  if (r.request().url().includes("Research-Library") || !existsSync(repo + p)) return r.fulfill({ status: 404, headers: h });
  return r.fulfill({ body: readFileSync(repo + (swap || p)), headers: h });
});
const KEY = "github_pat_" + "A".repeat(40), sent = []; let keyState = 200, cached = 0, apis = 0;
ctx.on("request", q => { const a = q.headers().authorization; if (a) sent.push(new URL(q.url()).host); });
await ctx.route("https://api.github.com/**", async r => {
  const h = { "access-control-allow-origin": "*", "access-control-allow-headers": "authorization,accept,if-none-match", "access-control-expose-headers": "ETag" }, q = r.request();
  if (q.method() === "OPTIONS") return r.fulfill({ status: 204, headers: h });
  if (q.url().includes("/git/trees/")) {
    const a = (await q.allHeaders()).authorization, priv = q.url().includes("Research-Library"); trees++;
    if (noTree || down || (a && (a !== "Bearer " + KEY || keyState !== 200)) || (priv && !a)) return r.fulfill({ status: 404, headers: h });
    const ws = JSON.parse(list).contents.filter(w => w.repository.endsWith("Research-Library") === priv), path = w => [w.directory, w.pdf].join("/").split("/").filter(Boolean).join("/");
    return r.fulfill({ json: { truncated: false, tree: ws.filter(w => priv || existsSync(repo + path(w))).map(w => ({ path: path(w), sha: gitSha(priv ? PRIV : repo + (swap || path(w))) })) }, headers: h });
  }
  apis++; const good = (await q.allHeaders()).authorization === "Bearer " + KEY;
  if (good && keyState === 200 && (await q.allHeaders())['if-none-match'] === '"v1"') { cached++; return r.fulfill({ status: 304, headers: h }); }
  h.etag = '"v1"';
  return r.fulfill(good && keyState === 200 ? { body: readFileSync(process.env.PRIVATE_PDF || repo + "misc/grammar-derivative/main.pdf"), headers: h } : { status: good ? keyState : 401, headers: h });
});
await ctx.addInitScript(() => { // 共有画面の代わり
  window.__shared = []; window.__fail = "";
  navigator.canShare = d => !!d.files?.length;
  navigator.share = async d => { if (window.__fail) { const n = window.__fail; window.__fail = ""; throw new DOMException("x", n); } if (!navigator.userActivation.isActive) throw new DOMException("x", "NotAllowedError"); const f = d.files[0]; window.__shared.push([d.files.length, f.name, f.type, f.size, await f.slice(0, 5).text()]); };
});
const pg = await ctx.newPage(); pg.on("console", m => /Content Security Policy/.test(m.text()) && errors.push(m.text())); pg.on("pageerror", e => errors.push(e.message));
const shot = n => shots && pg.screenshot({ path: `${shots}/${n}.png` }), ok = n => console.log("OK", n);
const painted = () => pg.waitForFunction(() => document.querySelector(".page canvas") && document.querySelector(".textLayer span"), null, { timeout: 30000 });
const dlg = t => pg.locator("#btns button", { hasText: t }).click();
await pg.goto(url);
await pg.waitForFunction(async () => (await navigator.serviceWorker.ready) && navigator.serviceWorker.controller, null, { timeout: 60000 });
const all = JSON.parse(list).contents; assert.equal(await pg.locator("#works button").count(), all.length); await shot("1-home"); ok("一覧");
const heads = () => pg.$$eval("#works details", a => a.map(d => [d.dataset.tag, d.open, d.querySelectorAll("li").length])), tags = ["content", "matheducation", "literature", "ehon", "manga", "reading", "original"];
assert.deepEqual(await heads(), tags.map(t => [t, t === "content", all.filter(w => (w.tag || "content") === t).length])); ok("分類ごとに並び、最初はコンテンツだけ開く");
for (const t of tags.slice(1)) await pg.click(`#works details[data-tag=${t}] summary`); await pg.click("#works details[data-tag=content] summary"); await pg.waitForTimeout(200); await pg.reload(); await pg.waitForSelector("#works details"); assert.deepEqual((await heads()).map(h => h[1]), tags.map(t => t !== "content")); ok("開閉を覚える");
await pg.click("#works details[data-tag=content] summary"); await shot("1-home-open");
for (const w of all.filter(w => existsSync(`${repo}${w.directory}/${w.pdf}`))) { await pg.locator("#works button", { has: pg.locator("small") }).nth(await pg.$$eval("#works button", (a, t) => a.findIndex(b => b.firstChild.textContent === t), w.title)).click(); await pg.waitForSelector(".page canvas", { timeout: 30000 }); await pg.waitForTimeout(500); await shot("pdf-" + w.id); await pg.click("#back"); await pg.waitForSelector("#home:not([hidden])"); ok("表示 " + w.title); } // 文字のない漫画もあるので、描けたかだけを見る
const T = "TCS#1日本語版", openT = async () => { await pg.locator("#works button", { hasText: T }).click(); await painted(); };
const footers = async (h, sel) => { const st = await pg.addStyleTag({ content: `section{height:${h}}` }); const v = await pg.evaluate(s => document.querySelector(s).getBoundingClientRect().bottom <= innerHeight, sel); await st.evaluate(e => e.remove()); return v; }, tall = readFileSync("static/app.css", "utf8").match(/section\{height:([^;]+);/)[1].replace("100dvh", "calc(100dvh + 56px)");
assert.equal(await footers("calc(100dvh + 56px)", "#home footer"), false); assert.ok(await footers(tall, "#home footer"));
await openT(); assert.ok(await footers(tall, "#view footer")); ok("dvh がアドレスバー分ずれても、下のボタンが隠れない");
await pg.click("#send"); await pg.waitForFunction(() => window.__shared.length === 1); const wT = all.find(w => w.title === T);
assert.deepEqual(await pg.evaluate(() => window.__shared[0]), [1, "TCS＃1日本語版.pdf", "application/pdf", readFileSync(`${repo}${wT.directory}/${wT.pdf}`).length, "%PDF-"]); ok("PDFを送る: 表示中の PDF を作品名で渡す");
await pg.evaluate(() => { window.__fail = "AbortError"; }); await pg.click("#send"); await pg.waitForTimeout(400); assert.equal(await pg.locator("#dlg[open]").count(), 0); ok("PDFを送る: やめたら何も出さない");
await pg.evaluate(() => { window.__fail = "NotAllowedError"; }); await pg.click("#send"); await pg.locator("#msg", { hasText: "共有画面を開けません" }).waitFor(); await dlg("もう一度"); await pg.waitForFunction(() => window.__shared.length === 2);
await pg.evaluate(() => { window.__fail = "NotAllowedError"; }); await pg.click("#send"); const dl = pg.waitForEvent("download"); await dlg("端末に保存する"); assert.equal((await dl).suggestedFilename(), "TCS＃1日本語版.pdf"); ok("PDFを送る: 開けないときは、やり直しか端末に保存");
await pg.setViewportSize({ width: 360, height: 700 }); await shot("2-send-360"); assert.ok(await pg.evaluate(() => document.querySelector("#refresh").getBoundingClientRect().right <= innerWidth && document.querySelector("#title").offsetWidth >= 80)); await pg.setViewportSize(devices["Pixel 7"].viewport); await pg.waitForTimeout(500); ok("PDFを送る: 幅 360 でも収まる");
pg.once("dialog", d => d.accept("5")); await pg.click("#page"); await pg.waitForFunction(() => document.querySelector("#page").textContent.startsWith("5 /")); ok("ページ移動");
const width = () => pg.evaluate(() => document.querySelector(".page").offsetWidth), w0 = await width();
const cdp = await ctx.newCDPSession(pg), touch = (type, a) => cdp.send("Input.dispatchTouchEvent", { type, touchPoints: a.map(([x, y], id) => ({ x, y, id })) });
await touch("touchStart", [[180, 400], [230, 400]]); for (let i = 1; i <= 5; i++) await touch("touchMove", [[180 - 10 * i, 400], [230 + 10 * i, 400]]); await touch("touchEnd", []);
await pg.waitForTimeout(800); assert.ok(await width() > w0 * 2); await shot("2-pinch"); ok("2本指で拡大"); await pg.click("#fit"); await pg.waitForTimeout(300); assert.equal(await width(), w0); ok("幅に合わせる");
await pg.click("#find"); await pg.fill("#q", "モノイド"); await pg.press("#q", "Enter"); await pg.waitForFunction(() => /\d+\/\d+/.test(document.querySelector("#count").textContent)); await shot("3-find"); ok("検索 " + await pg.textContent("#count")); await pg.click("#fclose");
pg.once("dialog", d => d.accept("7")); await pg.click("#page"); await pg.waitForTimeout(700);
await pg.goBack(); await pg.waitForSelector("#home:not([hidden])"); ok("Android の戻る");
await openT(); await pg.waitForFunction(() => document.querySelector("#page").textContent.startsWith("7 /")); ok("読んだ位置へ戻る");
await pg.click("#refresh"); await pg.locator("#toast", { hasText: "すでに最新" }).waitFor(); swap = "13_arity-and-positive-evidence/japanese/main_JP.pdf"; await pg.click("#refresh"); await pg.locator("#toast", { hasText: "入れ替えました" }).waitFor(); swap = null; ok("ファイル更新");
await pg.click("#back"); await pg.locator("#works button", { hasText: "金澤文法" }).click(); await pg.waitForSelector("#dlg[open]"); await shot("4-private");
const fc = pg.waitForEvent("filechooser"); await dlg("端末に保存した"); await (await fc).setFiles(repo + "misc/grammar-derivative/main.pdf"); await painted(); ok("非公開の作品は端末から取り込み"); await pg.click("#back");
await pg.evaluate(async () => { for (const k of await (await caches.open("kuritexwork-pdf")).keys()) if (k.url.includes("kanazawa")) await (await caches.open("kuritexwork-pdf")).delete(k); });
await pg.locator("#works button", { hasText: "金澤文法" }).click(); await dlg("鍵を登録"); await pg.waitForSelector("#kdlg[open]"); await shot("6-key");
assert.match(await pg.getAttribute("#make", "href"), /contents=read/);
await pg.fill("#kval", "ghp_" + "a".repeat(36)); await pg.click("#ksave"); await pg.locator("#kerr", { hasText: "旧式" }).waitFor();
await pg.fill("#kval", "github_pat_" + "B".repeat(40)); await pg.click("#ksave"); await pg.locator("#kerr", { hasText: "期限" }).waitFor(); ok("違う鍵は入れ直し");
await pg.fill("#kval", KEY); await pg.click("#ksave"); await painted(); await pg.waitForTimeout(800); await shot("7-kanazawa"); ok("鍵で自動取得");
if (process.env.PRIVATE_PDF) { // 原文ボタン
  await pg.locator(".annotationLayer .toggle a").first().waitFor({ state: "attached", timeout: 15000 }); const a = pg.locator(".annotationLayer .toggle a").first(); await a.scrollIntoViewIfNeeded(); await pg.waitForTimeout(1500); const b = await a.boundingBox(); await shot("8-en-off");
  await pg.touchscreen.tap(b.x + b.width / 2, b.y - 8); await pg.waitForTimeout(2500); await shot("9-en-on"); ok("原文ボタン（ボタンの少し外を押す）");
  const bs = await pg.evaluate(() => { const t = [...document.querySelectorAll('.page[data-page-number="1"] .toggle')].sort((a, b) => a.getBoundingClientRect().top - b.getBoundingClientRect().top); t.forEach((x, i) => x.querySelector("a").addEventListener("click", e => { if (!e.isTrusted || !window.__seen) window.__hit = i; }, true)); return t.map(x => { const r = x.getBoundingClientRect(); return [r.x + r.width / 2, r.y + r.height / 2]; }); });
  for (const [i, [x, y]] of bs.entries()) { await pg.touchscreen.tap(x, y); await pg.waitForTimeout(350); assert.equal(await pg.evaluate(() => window.__hit), i); } ok(`密集した原文ボタン ${bs.length} 個を押し分け`);
}
await pg.click("#refresh"); await pg.locator("#toast", { hasText: "すでに最新" }).waitFor(); keyState = 404; await pg.click("#refresh"); await pg.locator("#kerr", { hasText: "読めませんでした" }).waitFor(); await pg.click("#kcancel"); keyState = 200; assert.ok(await pg.locator(".page canvas").count()); ok("鍵が使えなくても表示中の PDF は残る");
assert.deepEqual([...new Set(sent)], ["api.github.com"]); ok("鍵の送り先は api.github.com だけ"); await pg.click("#back");
const names = () => pg.evaluate(async () => (await (await caches.open("kuritexwork-pdf")).keys()).length);
swap = "13_arity-and-positive-evidence/japanese/main_JP.pdf"; await pg.click("#renew"); await pg.locator("#toast", { hasText: /\d+件の PDF を新しく/ }).waitFor({ timeout: 60000 }); await shot("10-renew"); assert.equal(await names(), all.length); ok("全刷新: 未取得も含めて全作品");
swap = null; await pg.click("#renew"); await pg.locator("#toast", { hasText: /\d+件の PDF を新しく/ }).waitFor({ timeout: 60000 }); const all0 = [raws, apis, trees]; await pg.click("#renew"); await pg.locator("#toast", { hasText: "すべて最新です" }).waitFor({ timeout: 60000 }); assert.deepEqual([raws, apis, trees], [all0[0], all0[1], all0[2] + 2]); ok("全刷新: 変更なしなら一覧の照合だけで、PDF は1件も受け取らない");
await pg.evaluate(async () => { const c = await caches.open("kuritexwork-pdf"); for (const k of await c.keys()) { const r = await c.match(k), h = new Headers(r.headers); h.delete("x-sha"); await c.put(k, new Response(await r.arrayBuffer(), { headers: h })); } });
const all1 = [raws, apis]; await pg.click("#renew"); await pg.locator("#toast", { hasText: "すべて最新です" }).waitFor({ timeout: 60000 }); assert.deepEqual([raws, apis], all1); ok("全刷新: 1.6.1 までに保存した PDF も受け取り直さない");
noTree = true; const c0 = cached, r0 = raws, priv = all.filter(w => w.repository.endsWith("Research-Library")).length; await pg.click("#renew"); await pg.locator("#toast", { hasText: "すべて最新です" }).waitFor({ timeout: 60000 }); assert.deepEqual([cached - c0, raws - r0], [priv, all.length - priv]); noTree = false; ok("全刷新: 一覧を照合できないときは、1件ずつ確認する");
keyState = 404; await pg.click("#renew"); await pg.locator("#msg", { hasText: "前のままです" }).waitFor(); await dlg("閉じる"); keyState = 401; await pg.click("#renew"); await pg.locator("#kerr", { hasText: "期限" }).waitFor(); await pg.click("#kcancel"); keyState = 200; assert.equal(await names(), all.length); ok("全刷新: 失敗しても前の PDF が残る");
await pg.evaluate(() => { window.__k = localStorage.getItem("ktw-key"); localStorage.removeItem("ktw-key"); }); await pg.click("#renew"); await pg.locator("#msg", { hasText: "鍵が必要" }).waitFor(); await dlg("閉じる"); await pg.evaluate(() => localStorage.setItem("ktw-key", window.__k)); ok("全刷新: 鍵がなければ公開の作品だけ");
await openT(); await pg.waitForFunction(() => document.querySelector("#page").textContent.startsWith("7 /")); await pg.click("#back"); ok("全刷新の後も読んだ位置へ戻る");
await ctx.setOffline(true); srv.closeAllConnections(); await pg.reload(); await openT(); ok("通信なしで起動と閲覧"); await pg.click("#back");
await pg.click("#grow"); await pg.locator("#msg", { hasText: "通信できません" }).waitFor(); await dlg("閉じる"); ok("通信なしの GrowUp"); down = true; await pg.click("#renew"); await pg.locator("#msg", { hasText: "通信できません" }).waitFor(); await dlg("閉じる"); assert.equal(await names(), all.length); down = false; ok("通信なしの全刷新"); await ctx.setOffline(false);
await pg.click("#grow"); await pg.locator("#msg", { hasText: "最新版です" }).waitFor(); await dlg("閉じる"); ok("GrowUp 更新なし");
const j = JSON.parse(list); j.contents.push({ ...j.contents[4], id: "added", title: "追加作品" }); list = JSON.stringify(j);
await pg.click("#grow"); await pg.locator("#msg", { hasText: "追加作品" }).waitFor(); await dlg("更新する"); await pg.locator("#works button", { hasText: "追加作品" }).waitFor(); ok("GrowUp 作品一覧だけ");
root = "node_modules/.site2"; corrupt = "app.js"; await pg.reload(); assert.equal(await pg.textContent("#ver"), VER); ok("押すまで新しい版にならない");
await pg.click("#grow"); await pg.locator("#msg", { hasText: "9.9.9" }).waitFor(); await shot("5-growup"); await dlg("更新する"); await pg.locator("#msg", { hasText: "検証に失敗" }).waitFor(); await dlg("閉じる"); await pg.reload(); assert.equal(await pg.textContent("#ver"), VER); ok("壊れた版は入れない");
corrupt = ""; await pg.click("#grow"); await pg.locator("#msg", { hasText: "9.9.9" }).waitFor(); await dlg("更新する"); await pg.waitForFunction(() => document.querySelector("#ver").textContent === "9.9.9", null, { timeout: 15000 }).catch(async e => { console.log(await pg.evaluate(async () => [document.querySelector("#ver").textContent, document.querySelector("#msg").textContent, document.querySelector("#dlg").open, document.querySelector("#toast").textContent, await caches.keys(), await (await (await caches.open("kuritexwork-meta")).match(location.href.split("#")[0] + "__current"))?.text()])); throw e; }); ok("GrowUp 新しい版");
await pg.locator("#works button", { hasText: "追加作品" }).waitFor(); await openT(); await pg.waitForFunction(() => document.querySelector("#page").textContent.startsWith("7 /")); ok("更新後も PDF・一覧・位置が残る");
assert.deepEqual(errors, []); console.log("すべて合格"); await br.close(); srv.close(); rmSync("node_modules/.site2", { recursive: true });
