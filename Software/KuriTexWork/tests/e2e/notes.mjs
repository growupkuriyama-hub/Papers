// コメントの通し試験: スマホ版と PC 版を、同じ代用リポジトリにつないで往復させる（本物の GitHub には接続しない）
// PLAYWRIGHT_DIR=<node_modules>/ node tests/e2e/notes.mjs <拡張機能> <Android 版の site> [画面写真の保存先]
import fs from "node:fs"; import path from "node:path"; import { createServer } from "node:http"; import { execFileSync } from "node:child_process"; import { createRequire } from "node:module";
import { chromium, setup, url, sh, root } from "./lib.mjs";
const { devices } = createRequire(process.env.PLAYWRIGHT_DIR || "/opt/npm-tools/node_modules/")("playwright");
const [ext = path.join(root, "extension"), site = path.join(root, "android/site"), shots] = process.argv.slice(2);
let bad = 0; const ok = (v, m) => { console.log(v ? "○" : "×", m); if (!v) bad++; };
const f = setup(path.join(root, "tests/sample")), papers = path.resolve(root, "../.."), PDF = path.join(papers, "misc/grammar-derivative/main.pdf"), PDF2 = path.join(papers, "misc/can-a-pencil-flip-a-coin/pencil-ja.pdf");
const gh = path.join(f.base, "gh/growupkuriyama-hub/KuriTexWork-Comments.git"), seed = path.join(f.base, "seed");
sh(f.base, "git", "init", "-q", "--bare", gh); for (const k of ["allowFilter", "allowAnySHA1InWant"]) sh(gh, "git", "config", "uploadpack." + k, "true");
sh(f.base, "git", "clone", "-q", gh, seed); fs.writeFileSync(path.join(seed, "README.md"), "x"); sh(seed, "git", "add", "-A"); sh(seed, "git", "commit", "-qm", "init"); sh(seed, "git", "push", "-q", "origin", "HEAD:main");
const setPdf = (file, gen) => { const d = path.join(f.home, "data/preview/kanazawa"); fs.mkdirSync(d, { recursive: true }); fs.copyFileSync(file, path.join(d, gen + ".pdf")); fs.writeFileSync(path.join(d, "current.json"), JSON.stringify({ gen, texHash: "", engine: "pdflatex", time: "" })); };
setPdf(PDF, "20260101000000-aaaaaa");

// ---- スマホ側: GitHub API を代用リポジトリで答える
const git = (input, ...a) => execFileSync("git", a, { cwd: gh, input, env: process.env, stdio: ["pipe", "pipe", "pipe"] }).toString().trim();
const KEY = "github_pat_" + "A".repeat(40), WIDE = "github_pat_" + "W".repeat(40), RO = "github_pat_" + "R".repeat(40), writes = []; let phonePdf = PDF;
function api(q, body, key) {
  const p = decodeURIComponent(new URL(q.url()).pathname), C = "/repos/growupkuriyama-hub/KuriTexWork-Comments";
  if (![KEY, WIDE, RO].includes(key)) return [401, "{}"];
  if (p === "/repos/growupkuriyama-hub/Research-Library") return [key === WIDE ? 200 : 404, "{}"];
  if (p.startsWith("/repos/growupkuriyama-hub/Research-Library/contents/")) return [200, fs.readFileSync(phonePdf)];
  if (p === C) return [200, "{}"];
  if (p === C + "/git/trees/main") return [200, JSON.stringify({ truncated: false, tree: git("", "-c", "core.quotePath=false", "ls-tree", "-r", "main").split("\n").map(l => { const [m, n] = l.split("\t"), [, type, sha] = m.split(" "); return { path: n, type, sha }; }) })];
  if (p.startsWith(C + "/git/blobs/")) return [200, execFileSync("git", ["cat-file", "blob", p.split("/").pop()], { cwd: gh })];
  if (p.startsWith(C + "/contents/") && q.method() === "PUT") {
    if (key === RO) return [403, "{}"];
    const file = p.slice((C + "/contents/").length), j = JSON.parse(body), tip = git("", "rev-parse", "main"); let cur = ""; try { cur = git("", "rev-parse", "main:" + file); } catch { }
    if (cur !== (j.sha || "")) return [cur && !j.sha ? 422 : 409, "{}"];
    writes.push(file);
    const sha = git(Buffer.from(j.content, "base64"), "hash-object", "-w", "--stdin"), env = { ...process.env, GIT_INDEX_FILE: path.join(f.base, "idx") }, g = (...a) => execFileSync("git", a, { cwd: gh, env }).toString().trim();
    fs.rmSync(env.GIT_INDEX_FILE, { force: true }); g("read-tree", tip); g("update-index", "--add", "--cacheinfo", `100644,${sha},${file}`); g("update-ref", "refs/heads/main", g("commit-tree", g("write-tree"), "-p", tip, "-m", j.message), tip);
    return [200, JSON.stringify({ content: { sha } })];
  }
  return [404, "{}"];
}
const types = { html: "text/html", js: "text/javascript", mjs: "text/javascript", css: "text/css", json: "application/json", png: "image/png", wasm: "application/wasm", webmanifest: "application/manifest+json" };
const srv = createServer((q, s) => { let p = decodeURIComponent(q.url.split("?")[0]).replace("/KuriTexWork/", "/"); if (p === "/") p = "/index.html"; if (!fs.existsSync(site + p)) return s.writeHead(404).end(); s.writeHead(200, { "Content-Type": types[p.split(".").pop()] || "application/octet-stream" }); s.end(fs.readFileSync(site + p)); }).listen(0);
const br = await chromium.launch(), ctx = await br.newContext({ ...devices["Pixel 7"], locale: "ja-JP" }), errors = [], cors = { "access-control-allow-origin": "*", "access-control-allow-headers": "*,authorization", "access-control-allow-methods": "*" };
await ctx.route("https://raw.githubusercontent.com/**", r => r.fulfill({ status: 404, headers: cors }));
await ctx.route("https://api.github.com/**", async r => { const q = r.request(); if (q.method() === "OPTIONS") return r.fulfill({ status: 204, headers: cors }); const [status, body] = api(q, q.postData(), ((await q.allHeaders()).authorization || "").replace("Bearer ", "")); return r.fulfill({ status, body, headers: cors }); });
const watch = (p, n) => { p.on("pageerror", e => errors.push(n + e.stack)); p.on("console", m => /Content Security|notes/.test(m.text()) && errors.push(n + m.text())); return p; };
const M = watch(await ctx.newPage(), "スマホ "), shot = (p, n) => shots && p.screenshot({ path: `${shots}/${n}.png` });
const painted = p => p.waitForFunction(() => document.querySelector(".pdfViewer .page canvas") && document.querySelector(".textLayer span"), null, { timeout: 30000 });
const synced = p => p.waitForFunction(() => /^同期済み/.test(document.querySelector(".note-state").textContent), null, { timeout: 30000 });
// n 番目付近の、日本語の長い文字列を選ぶ
const select = (p, skip = 0) => p.evaluate(skip => { const s = [...document.querySelectorAll('.pdfViewer .page[data-page-number="1"] .textLayer span')].filter(s => !s.children.length && s.textContent.replace(/\s/g, "").length >= 12)[skip], r = document.createRange(); r.setStart(s.firstChild, 2); r.setEnd(s.firstChild, 10); getSelection().removeAllRanges(); getSelection().addRange(r); return r.toString().replace(/\s/g, ""); }, skip);
const write = async (p, t) => { await p.fill("#notes textarea", t); await p.click(".note-save"); await p.waitForFunction(() => !document.querySelector("#notes textarea")); };
const texts = p => p.$$eval("#notes .note-text", l => l.map(e => e.textContent));
const marked = (p, q) => p.waitForFunction(() => document.querySelectorAll(".note-mark").length, null, { timeout: 15000 }).then(() => p.evaluate(q => { // 印の下にある文字が、選んだ文字か
  const m = document.querySelector(".note-mark").getBoundingClientRect(); for (const s of document.querySelectorAll(".textLayer span")) { if (s.children.length || !s.firstChild) continue; const i = s.textContent.indexOf(q[0]); for (let k = 0; k < s.textContent.length; k++) { const r = document.createRange(); r.setStart(s.firstChild, k); r.setEnd(s.firstChild, k + 1); const b = r.getBoundingClientRect(); if (Math.abs(b.left - m.left) < 1.5 && Math.abs(b.top - m.top) < 3) return s.textContent.slice(k).replace(/\s/g, "").startsWith(q.slice(0, 4)); } } return false; }, q));

await M.goto(`http://localhost:${srv.address().port}/KuriTexWork/`); await M.waitForSelector("#works button");
await M.evaluate(k => localStorage.setItem("ktw-key", JSON.stringify(k)), KEY);
await M.locator("#works button", { hasText: "金澤文法" }).click(); await painted(M);
const bub = "#pane .note-bubble", sync = async p => { await p.evaluate(() => document.querySelector(".note-sync").click()); await synced(p); };
// PDF の1ページ目の、縦 y（割合）あたりの文字の上をタップする
const spotOf = (p, k) => p.evaluate(k => { const s = [...document.querySelectorAll('.page[data-page-number="1"] .textLayer span')].filter(s => !s.children.length && s.textContent.replace(/\s/g, "").length >= 14)[k], r = document.createRange(); r.setStart(s.firstChild, 5); r.setEnd(s.firstChild, 6); const b = r.getBoundingClientRect(); return { x: b.x + b.width / 2, y: b.y + b.height / 2, c: s.textContent[5] }; }, k);
const tap = async (p, k) => { const s = await spotOf(p, k); await p.touchscreen.tap(s.x, s.y); return s; };
const pinAt = (p, s) => p.waitForFunction(s => [...document.querySelectorAll(".note-pin")].some(m => { const r = m.getBoundingClientRect(); return Math.abs((r.left + r.right) / 2 - s.x) < 8 && Math.abs(r.bottom + 5 - s.y) < 8; }), s, { timeout: 8000 }).then(() => true, () => false);
const openPin = async (p, t) => { for (const m of await p.locator(".note-pin, .note-mark").all()) { const r = await m.boundingBox(); if (!r) continue; await p.touchscreen.tap(r.x + r.width / 2, r.y + r.height / 2); if (await p.locator(bub + " .note-text", { hasText: t }).count()) return true; } return false; };
// 鍵がなくても、画面を切り替えずに書ける
await M.click("#memo"); ok(await M.isVisible("#memobar") && await M.isHidden("#notes"), "スマホ: 💬 を押しても画面は切り替わらない"); await shot(M, "m0-mode");
const s1 = await tap(M, 1); await M.waitForSelector(bub + " textarea"); ok(await M.evaluate(() => document.activeElement.tagName === "TEXTAREA"), "スマホ: タップした所に吹き出しが出て、すぐ書ける"); await M.keyboard.type("書きかけ"); await shot(M, "m1-write");
await M.reload(); await painted(M); await M.waitForSelector(bub + " textarea"); ok(await M.inputValue(bub + " textarea") === "書きかけ", "スマホ: 書きかけは、アプリが閉じられても残る");
await M.fill(bub + " textarea", "ここ、例がほしい\n<b>2行目</b>"); await M.click(bub + " .note-save"); ok(await M.isHidden(bub) && await pinAt(M, s1), "スマホ: 保存すると、タップした文字に印が付く（" + s1.c + "）");
await M.click("#memo"); const s2 = await tap(M, 30); await M.fill(bub + " textarea", "連続1"); const s3 = await tap(M, 16); await M.fill(bub + " textarea", "連続2"); await shot(M, "m2-next"); await tap(M, 6); await M.waitForSelector(bub + " textarea"); await M.click("#memo");
ok(await pinAt(M, s2) && await pinAt(M, s3) && await M.isHidden(bub) && await M.textContent("#memo") === "💬3", "スマホ: 続けてタップするだけで、書いた分が保存される（空の吹き出しは残らない）");
// 書く状態でもスクロールできる
await M.click("#memo"); const top0 = await M.evaluate(() => document.querySelector(".scroll").scrollTop); const cdp = await ctx.newCDPSession(M); const touch = (type, y) => cdp.send("Input.dispatchTouchEvent", { type, touchPoints: y ? [{ x: 200, y }] : [] }); await touch("touchStart", 560); for (let y = 540; y >= 360; y -= 20) { await touch("touchMove", y); await M.waitForTimeout(16); } await touch("touchEnd"); await M.waitForTimeout(600); ok(await M.evaluate(() => document.querySelector(".scroll").scrollTop) > top0 + 100 && await M.isHidden(bub), "スマホ: 書く状態でもスクロールでき、吹き出しは出ない"); await M.evaluate(() => { document.querySelector(".scroll").scrollTop = 0; });
// 余白（文字のない所）
await M.touchscreen.tap(14, 300); await M.fill(bub + " textarea", "余白メモ"); await M.click(bub + " .note-save"); ok(await pinAt(M, { x: 14, y: 300 }), "スマホ: 余白にも書ける"); await shot(M, "m3-pins");
// 拡大しても、印は同じ文字に付く
await M.click("#plus"); await M.waitForTimeout(1200); ok(await pinAt(M, await spotOf(M, 1)), "スマホ: 拡大しても同じ文字に付く"); await M.click("#fit"); await M.waitForTimeout(1200);
await M.click("#memo"); ok(await openPin(M, "余白メモ"), "スマホ: 印をタップすると吹き出しで読める"); await M.locator(bub + " button", { hasText: "削除" }).click(); await M.locator(bub + " button", { hasText: "本当に削除" }).click(); await M.waitForFunction(() => document.querySelectorAll(".note-pin").length === 3);
// 文字の選択からも書ける
const q1 = await select(M); await M.waitForSelector("#note-pop:not([hidden])"); await M.click("#note-pop"); await M.fill(bub + " textarea", "選んだ文章へ"); await M.click(bub + " .note-save"); ok(await marked(M, q1), "スマホ: 文字を選んで書くと、その文章に印が付く");
// 一覧
await M.click("#memo"); await M.click("#memolist"); await M.waitForSelector("#notes:not([hidden])"); await shot(M, "m4-list"); await M.goBack(); ok(await M.isHidden("#notes") && await M.isVisible("#view"), "スマホ:「戻る」で一覧だけ閉じる");
await M.click("#memolist"); await M.locator(".note-row", { hasText: "連続2" }).click(); ok(await M.isHidden("#notes") && /連続2/.test(await M.textContent(bub)), "スマホ: 一覧から選ぶと、その場所で吹き出しが開く"); await M.locator(bub + " .note-x").click();
// 鍵の登録
await M.click("#memokey"); await M.waitForSelector("#kdlg[open]");
ok(/contents=write/.test(await M.getAttribute("#make", "href")) && await M.textContent("#krepo") === "KuriTexWork-Comments", "スマホ: コメント専用の鍵を作るリンク");
await M.fill("#kval", WIDE); await M.click("#ksave"); await M.locator("#kerr", { hasText: "Research-Library にも届きます" }).waitFor(); ok(true, "スマホ: 権限の広すぎる鍵は断る");
await M.fill("#kval", KEY); await M.click("#ksave"); await synced(M); ok(writes.length === 5 && await M.isHidden("#memokey"), "スマホ: 登録するとすぐに送信（" + writes.length + "）");

// ---- PC 側
const c = await f.launch(ext), P = watch(await c.newPage(), "PC "); await P.goto(url("kanazawa")); await painted(P); await P.click("#tb-notes"); await synced(P);
ok((await texts(P)).includes("ここ、例がほしい\n<b>2行目</b>") && await P.textContent("#tb-notes") === "💬 4" && await pinAt(P, await spotOf(P, 1)), "PC: スマホの吹き出しが、同じ文字に付いて届く");
ok(await marked(P, q1), "PC: 同じ文字に印が付く"); await shot(P, "p1-list");
await P.click("#notes .note-where"); await P.waitForSelector(".note-mark.flash"); ok(true, "PC: 一覧から場所へ移動");
await P.locator(".note-item", { hasText: "ここ、例" }).locator("button", { hasText: "返信" }).click(); await P.fill("#notes textarea", "PC から返信"); await P.press("#notes textarea", "Control+Enter"); await P.waitForFunction(() => !document.querySelector("#notes textarea")); await synced(P);
ok(!/組版/.test(await P.textContent("#st-msg")), "PC: Ctrl+Enter は保存になり、組版は動かない");
const q2 = await select(P, 3); await P.waitForSelector("#note-pop:not([hidden])"); await shot(P, "p2-select"); await P.click("#note-pop"); await write(P, "PC で書いたメモ"); await synced(P); ok(q2 && (await texts(P)).includes("PC で書いたメモ"), "PC: 文字を選んで書く");
await P.click(".note-work"); await write(P, "全体の感想"); await P.click(".note-page"); await write(P, "このページの感想"); await synced(P); await P.waitForSelector(".note-badge");
// PC → スマホ
await sync(M); await M.click("#memolist"); await M.waitForFunction(() => document.querySelectorAll(".note-row").length === 7); const t = await M.textContent("#notes"); ok(["PC で書いたメモ", "全体の感想", "このページの感想", "返信1"].every(x => t.includes(x)), "スマホ: PC のコメントが一覧に届く"); await M.locator(".note-row", { hasText: "全体の感想" }).click(); ok(await M.isVisible(bub), "スマホ: 場所のないコメントも吹き出しで読める"); await M.locator(bub + " .note-x").click(); ok(await openPin(M, "PC から返信"), "スマホ: PC の返信が吹き出しに出る"); await shot(M, "m5-thread");
// 同時編集
await ctx.setOffline(true); await M.locator(bub + " button", { hasText: "編集" }).first().click(); await M.fill(bub + " textarea", "スマホで直した"); await M.click(bub + " .note-save"); await M.locator("#memostate", { hasText: "未送信あり" }).waitFor(); ok(await openPin(M, "スマホで直した"), "スマホ: 圏外でも保存できる");
await P.waitForTimeout(50); await P.locator(".note-item", { hasText: "ここ、例" }).locator("button", { hasText: "返信" }).click(); await write(P, "同時の返信"); await synced(P);
await ctx.setOffline(false); await sync(M); await sync(P); await P.locator(".note-text", { hasText: "スマホで直した" }).waitFor(); await M.locator(bub + " .note-text", { hasText: "同時の返信" }).waitFor();
for (const [n, l] of [["スマホ", await M.$$eval(bub + " .note-text", l => l.map(e => e.textContent))], ["PC", await texts(P)]]) ok(["スマホで直した", "PC から返信", "同時の返信"].every(x => l.includes(x)), n + ": 両方で同時に書いても、どちらも残る");
// 解決・削除
await P.locator(".note-item", { hasText: "全体の感想" }).locator("button", { hasText: "解決済みにする" }).click(); await P.waitForFunction(() => document.querySelectorAll("#notes .note-item").length === 6); const del = P.locator(".note-item", { hasText: "このページの感想" }).locator(".note-meta button").nth(1); await del.click(); await P.waitForTimeout(100); await del.click(); await P.waitForFunction(() => document.querySelectorAll("#notes .note-item").length === 5); await synced(P);
await sync(M); await M.click("#memolist"); await M.waitForFunction(() => document.querySelectorAll(".note-row").length === 5); ok(/1件/.test(await M.textContent(".note-done")), "解決済みと削除が、もう一方にも反映される");
// 日本語入力中に同期が届いても、入力欄を作り直さない
await P.click(".note-page"); await P.type("#notes textarea", "入力中"); await P.click(".note-sync"); await synced(P); ok(await P.inputValue("#notes textarea") === "入力中", "PC: 入力中に同期しても消えない"); await P.click(".note-cancel");
// 別の PDF に入れ替わったとき
await M.goBack(); await M.click("#back"); await M.waitForSelector("#home:not([hidden])"); await shot(M, "m6-home"); ok(/💬5/.test(await M.locator("#works button", { hasText: "金澤文法" }).textContent()), "スマホ: 作品一覧に件数を表示");
phonePdf = PDF2; await M.locator("#works button", { hasText: "金澤文法" }).click(); await painted(M); await M.click("#refresh"); await M.locator("#toast", { hasText: "入れ替えました" }).waitFor(); await painted(M); await M.click("#memo"); await M.click("#memolist"); await M.locator(".note-row", { hasText: "位置不明" }).first().waitFor(); ok(/スマホで直した/.test(await M.textContent("#notes")), "文章が PDF から消えても、コメントは残る"); await shot(M, "m7-lost");
ok(sh(gh, "git", "show", "main:README.md") === "x" && sh(f.remote, "git", "log", "--oneline", "main").split("\n").length === 1, "コメント以外のファイルと原稿のリポジトリは変わらない");
ok(!errors.length, "画面の例外なし " + errors.join("\n").slice(0, 900));
console.log(bad ? `失敗 ${bad}件` : "すべて合格"); await c.close(); await br.close(); srv.close(); process.exit(bad ? 1 : 0);
