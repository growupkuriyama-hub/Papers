// Android 版の動作試験（Chromium のスマートフォン模擬）: node test.mjs [画面写真の保存先]
// 要 playwright。GitHub への通信は手元のファイルで代用する
import { createServer } from "node:http";
import { execFileSync } from "node:child_process";
import { existsSync, readFileSync, rmSync } from "node:fs";
import { createRequire } from "node:module";
import assert from "node:assert/strict";
const { chromium, devices } = createRequire(import.meta.url)(process.env.PLAYWRIGHT || "playwright");
const shots = process.argv[2], repo = "../../../", types = { html: "text/html", js: "text/javascript", mjs: "text/javascript", css: "text/css", json: "application/json", png: "image/png", wasm: "application/wasm", webmanifest: "application/manifest+json" };
let root = "site", corrupt = "";
execFileSync("node", ["build.mjs"], { env: { ...process.env, OUT: "node_modules/.site2", VERSION: "9.9.9" } });
const srv = createServer((q, s) => {
  let p = decodeURIComponent(q.url.split("?")[0]).replace("/KuriTexWork/", "/"); if (p === "/") p = "/index.html";
  if (!existsSync(root + p)) return s.writeHead(404).end();
  s.writeHead(200, { "Content-Type": types[p.split(".").pop()] || "application/octet-stream" }); s.end(p === "/" + corrupt ? "broken" : readFileSync(root + p));
}).listen(0);
const url = `http://localhost:${srv.address().port}/KuriTexWork/`;
const br = await chromium.launch(), ctx = await br.newContext({ ...devices["Pixel 7"], locale: "ja-JP" }), errors = [];
let list = readFileSync("../config/contents.json"), swap = null;
await ctx.route("https://raw.githubusercontent.com/**", r => {
  const p = decodeURIComponent(new URL(r.request().url()).pathname).split("/").slice(4).join("/"), h = { "access-control-allow-origin": "*" };
  if (p.endsWith("config/contents.json")) return r.fulfill({ body: list, headers: h });
  if (r.request().url().includes("Research-Library") || !existsSync(repo + p)) return r.fulfill({ status: 404, headers: h });
  return r.fulfill({ body: readFileSync(repo + (swap || p)), headers: h });
});
const pg = await ctx.newPage(); pg.on("pageerror", e => errors.push(e.message));
const shot = n => shots && pg.screenshot({ path: `${shots}/${n}.png` }), ok = n => console.log("OK", n);
const painted = () => pg.waitForFunction(() => document.querySelector(".page canvas") && document.querySelector(".textLayer span"), null, { timeout: 30000 });
const dlg = t => pg.locator("#btns button", { hasText: t }).click();
await pg.goto(url);
await pg.waitForFunction(async () => (await navigator.serviceWorker.ready) && navigator.serviceWorker.controller, null, { timeout: 60000 });
const all = JSON.parse(list).contents; assert.equal(await pg.locator("#works button").count(), all.length); await shot("1-home"); ok("一覧");
for (const w of all.filter(w => existsSync(`${repo}${w.directory}/${w.pdf}`))) { await pg.locator("#works button", { hasText: w.title }).click(); await painted(); await pg.waitForTimeout(500); await shot("pdf-" + w.id); await pg.click("#back"); await pg.waitForSelector("#home:not([hidden])"); ok("表示 " + w.title); }
const T = "TCS#1日本語版", openT = async () => { await pg.locator("#works button", { hasText: T }).click(); await painted(); };
await openT();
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
const fc = pg.waitForEvent("filechooser"); await dlg("端末の PDF"); await (await fc).setFiles(repo + "misc/grammar-derivative/main.pdf"); await painted(); ok("非公開の作品は端末から取り込み"); await pg.click("#back");
await ctx.setOffline(true); srv.closeAllConnections(); await pg.reload(); await openT(); ok("通信なしで起動と閲覧"); await pg.click("#back");
await pg.click("#grow"); await pg.locator("#msg", { hasText: "通信できません" }).waitFor(); await dlg("閉じる"); ok("通信なしの GrowUp"); await ctx.setOffline(false);
await pg.click("#grow"); await pg.locator("#msg", { hasText: "最新版です" }).waitFor(); await dlg("閉じる"); ok("GrowUp 更新なし");
const j = JSON.parse(list); j.contents.push({ ...j.contents[4], id: "added", title: "追加作品" }); list = JSON.stringify(j);
await pg.click("#grow"); await pg.locator("#msg", { hasText: "追加作品" }).waitFor(); await dlg("更新する"); await pg.locator("#works button", { hasText: "追加作品" }).waitFor(); ok("GrowUp 作品一覧だけ");
root = "node_modules/.site2"; corrupt = "app.js"; await pg.reload(); assert.equal(await pg.textContent("#ver"), "1.0.0"); ok("押すまで新しい版にならない");
await pg.click("#grow"); await pg.locator("#msg", { hasText: "9.9.9" }).waitFor(); await shot("5-growup"); await dlg("更新する"); await pg.locator("#msg", { hasText: "検証に失敗" }).waitFor(); await dlg("閉じる"); await pg.reload(); assert.equal(await pg.textContent("#ver"), "1.0.0"); ok("壊れた版は入れない");
corrupt = ""; await pg.click("#grow"); await pg.locator("#msg", { hasText: "9.9.9" }).waitFor(); await dlg("更新する"); await pg.waitForFunction(() => document.querySelector("#ver").textContent === "9.9.9", null, { timeout: 15000 }).catch(async e => { console.log(await pg.evaluate(async () => [document.querySelector("#ver").textContent, document.querySelector("#msg").textContent, document.querySelector("#dlg").open, document.querySelector("#toast").textContent, await caches.keys(), await (await (await caches.open("kuritexwork-meta")).match(location.href.split("#")[0] + "__current"))?.text()])); throw e; }); ok("GrowUp 新しい版");
await pg.locator("#works button", { hasText: "追加作品" }).waitFor(); await openT(); await pg.waitForFunction(() => document.querySelector("#page").textContent.startsWith("7 /")); ok("更新後も PDF・一覧・位置が残る");
assert.deepEqual(errors, []); console.log("すべて合格"); await br.close(); srv.close(); rmSync("node_modules/.site2", { recursive: true });
