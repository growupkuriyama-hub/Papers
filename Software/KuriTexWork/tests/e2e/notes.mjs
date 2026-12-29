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
// 鍵がなくても書ける
const q1 = await select(M); await M.waitForSelector("#note-pop:not([hidden])"); await shot(M, "m1-select"); await M.click("#note-pop");
ok((await M.textContent(".note-write blockquote")).replace(/\s/g, "").includes(q1), "スマホ: 文字を選んでコメントを書き始める（" + q1 + "）");
await M.fill("#notes textarea", "書きかけ"); await M.reload(); await painted(M); await M.click("#memo"); ok(await M.inputValue("#notes textarea") === "書きかけ", "スマホ: 書きかけは、アプリが閉じられても残る");
await write(M, "ここ、例がほしい\n<b>2行目</b>"); await shot(M, "m2-list");
ok((await texts(M))[0] === "ここ、例がほしい\n<b>2行目</b>" && /端末だけに保存/.test(await M.textContent(".note-state")), "スマホ: 鍵がなくても端末に保存");
await M.goBack(); ok(await M.isHidden("#notes") && await M.isVisible("#view") && await M.textContent("#memo") === "💬1", "スマホ:「戻る」で一覧だけ閉じる");
ok(await marked(M, q1), "スマホ: 選んだ文字に印が付く"); await shot(M, "m3-mark");
// 鍵の登録
await M.click("#memo"); await M.locator(".note-state button").click(); await M.waitForSelector("#kdlg[open]"); await shot(M, "m4-key");
ok(/contents=write/.test(await M.getAttribute("#make", "href")) && await M.textContent("#krepo") === "KuriTexWork-Comments", "スマホ: コメント専用の鍵を作るリンク");
await M.fill("#kval", WIDE); await M.click("#ksave"); await M.locator("#kerr", { hasText: "Research-Library にも届きます" }).waitFor(); ok(true, "スマホ: 権限の広すぎる鍵は断る");
await M.fill("#kval", KEY); await M.click("#ksave"); await synced(M); ok(writes.length === 1, "スマホ: 登録するとすぐに送信");

// ---- PC 側
const c = await f.launch(ext), P = watch(await c.newPage(), "PC "); await P.goto(url("kanazawa")); await painted(P); await P.click("#tb-notes"); await synced(P);
ok((await texts(P))[0] === "ここ、例がほしい\n<b>2行目</b>" && await P.textContent("#tb-notes") === "💬 1", "PC: スマホのコメントが届く");
ok(await marked(P, q1), "PC: 同じ文字に印が付く"); await shot(P, "p1-list");
await P.click("#notes .note-where"); await P.waitForSelector(".note-mark.flash"); ok(true, "PC: 一覧から場所へ移動");
await P.locator(".note-item .note-acts button", { hasText: "返信" }).click(); await P.fill("#notes textarea", "PC から返信"); await P.press("#notes textarea", "Control+Enter"); await P.waitForFunction(() => !document.querySelector("#notes textarea")); await synced(P);
ok(!/組版/.test(await P.textContent("#st-msg")), "PC: Ctrl+Enter は保存になり、組版は動かない");
const q2 = await select(P, 3); await P.waitForSelector("#note-pop:not([hidden])"); await shot(P, "p2-select"); await P.click("#note-pop"); await write(P, "PC で書いたメモ"); await synced(P); ok(q2 && (await texts(P)).includes("PC で書いたメモ"), "PC: 文字を選んで書く");
await P.click(".note-work"); await write(P, "全体の感想"); await P.click(".note-page"); await write(P, "このページの感想"); await synced(P); await P.waitForSelector(".note-badge");
// PC → スマホ
await M.click(".note-sync"); await M.waitForFunction(() => document.querySelectorAll("#notes .note-item").length === 4); const t = await texts(M); ok(["PC から返信", "PC で書いたメモ", "全体の感想", "このページの感想"].every(x => t.includes(x)), "スマホ: PC のコメントと返信が届く"); await shot(M, "m5-both");
// 同時編集
await ctx.setOffline(true); await M.locator(".note-item", { hasText: "ここ、例" }).locator("button", { hasText: "編集" }).first().click(); await write(M, "スマホで直した"); await M.locator(".note-state", { hasText: "まだ同期できていません" }).waitFor(); ok((await texts(M)).includes("スマホで直した"), "スマホ: 圏外でも保存できる");
await P.waitForTimeout(50); await P.locator(".note-item", { hasText: "ここ、例" }).locator("button", { hasText: "返信" }).click(); await write(P, "同時の返信"); await synced(P);
await ctx.setOffline(false); await M.click(".note-sync"); await synced(M); await P.click(".note-sync"); await P.locator(".note-text", { hasText: "スマホで直した" }).waitFor();
for (const [n, p] of [["スマホ", M], ["PC", P]]) { const l = await texts(p); ok(["スマホで直した", "PC から返信", "同時の返信"].every(x => l.includes(x)), n + ": 両方で同時に書いても、どちらも残る"); }
// 解決・削除
await P.locator(".note-item", { hasText: "全体の感想" }).locator("button", { hasText: "解決済みにする" }).click(); await P.waitForFunction(() => document.querySelectorAll("#notes .note-item").length === 3); const del = P.locator(".note-item", { hasText: "このページの感想" }).locator(".note-meta button").nth(1); await del.click(); await P.waitForTimeout(100); await del.click(); await P.waitForFunction(() => document.querySelectorAll("#notes .note-item").length === 2); await synced(P);
await M.click(".note-sync"); await M.waitForFunction(() => document.querySelectorAll("#notes .note-item").length === 2); ok(/1件/.test(await M.textContent(".note-done")), "解決済みと削除が、もう一方にも反映される");
// 日本語入力中に同期が届いても、入力欄を作り直さない
await P.click(".note-page"); await P.type("#notes textarea", "入力中"); await P.click(".note-sync"); await synced(P); ok(await P.inputValue("#notes textarea") === "入力中", "PC: 入力中に同期しても消えない"); await P.click(".note-cancel");
// 別の PDF に入れ替わったとき
await M.goBack(); await M.click("#back"); await M.waitForSelector("#home:not([hidden])"); await shot(M, "m6-home"); ok(/💬2/.test(await M.locator("#works button", { hasText: "金澤文法" }).textContent()), "スマホ: 作品一覧に件数を表示");
phonePdf = PDF2; await M.locator("#works button", { hasText: "金澤文法" }).click(); await painted(M); await M.click("#refresh"); await M.locator("#toast", { hasText: "入れ替えました" }).waitFor(); await painted(M); await M.click("#memo"); await M.locator(".note-where", { hasText: "位置不明" }).first().waitFor(); ok((await texts(M)).includes("スマホで直した"), "文章が PDF から消えても、コメントは「位置不明」で残る"); await shot(M, "m7-lost");
ok(sh(gh, "git", "show", "main:README.md") === "x" && sh(f.remote, "git", "log", "--oneline", "main").split("\n").length === 1, "コメント以外のファイルと原稿のリポジトリは変わらない");
ok(!errors.length, "画面の例外なし " + errors.join("\n").slice(0, 900));
console.log(bad ? `失敗 ${bad}件` : "すべて合格"); await c.close(); await br.close(); srv.close(); process.exit(bad ? 1 : 0);
