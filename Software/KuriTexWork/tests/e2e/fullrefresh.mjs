// 「全刷新」の通し試験（GitHub の代わりにローカルの代用リポジトリ）
import fs from "node:fs"; import path from "node:path";
import { setup, url, sh } from "./lib.mjs";
// 日本語 TeX のない環境でも組版まで確かめられるよう、英文だけの原稿を使う
const src = fs.mkdtempSync("/tmp/ktw-src-"), TEX = "\\documentclass{article}\n\\begin{document}\nHello.\n\\end{document}\n"; fs.writeFileSync(path.join(src, "main.tex"), TEX);
const f = setup(src), ok = (v, m) => { console.log(v ? "○" : "×", m); if (!v) process.exitCode = 1; };
const gh = path.join(f.base, "gh/growupkuriyama-hub/Papers.git"), user = path.join(f.base, "user"), pc = path.join(user, "Documents/GitHub"), wc = path.join(f.base, "papers");
sh(f.base, "git", "init", "-q", "--bare", gh); sh(f.base, "git", "clone", "-q", gh, wc);
const push = s => { fs.writeFileSync(path.join(wc, "a.tex"), s); sh(wc, "git", "add", "-A"); sh(wc, "git", "commit", "-qm", s); sh(wc, "git", "push", "-q", "origin", "HEAD:main"); };
const cf = path.join(f.home, "config/contents.json"), conf = JSON.parse(fs.readFileSync(cf, "utf8")); for (const c of conf.contents) c.engine = "pdflatex"; fs.writeFileSync(cf, JSON.stringify(conf));
const shogatsu = s => { sh(f.other, "git", "pull", "-q", "origin", "main"); fs.writeFileSync(path.join(f.other, "Essays/02_shogatsu/main.tex"), TEX.replace("Hello", s)); sh(f.other, "git", "commit", "-qam", s); sh(f.other, "git", "push", "-q", "origin", "HEAD:main"); };
shogatsu("First"); push("v1"); fs.mkdirSync(pc, { recursive: true });
for (const n of ["Papers", "Research-Library"]) sh(pc, "git", "clone", "-q", `https://github.com/growupkuriyama-hub/${n}.git`);
// 補助プログラムから見た利用者のフォルダーを、試験用に差し替える
const exe = path.join(f.home, "app/kuritexwork-host"), real = exe + "-real"; fs.renameSync(exe, real);
fs.writeFileSync(exe, `#!/bin/sh\nHOME='${user}' exec '${real}' "$@"\n`, { mode: 0o755 });
const c = await f.launch(), errors = [], a = await c.newPage(); a.on("pageerror", e => errors.push(e.stack)); await a.goto(url("shogatsu")); await a.waitForFunction(() => /全\d/.test(document.getElementById("st-pos").textContent) && document.getElementById("placeholder").hidden); await a.goto(url("kanazawa"));
await a.waitForFunction(() => /全\d/.test(document.getElementById("st-pos").textContent) && document.getElementById("placeholder").hidden);
const pdfHas = (p, t) => p.waitForFunction(t => [...document.querySelectorAll("#right .textLayer")].map(e => e.textContent).join("").includes(t), t, { timeout: 30000 }).then(() => true, () => false);
const file = path.join(pc, "Papers/a.tex"), read = () => fs.readFileSync(file, "utf8"), B = "#menubar >> text=全刷新";
const until = re => a.waitForFunction(s => new RegExp(s).test(document.getElementById("st-msg").textContent), re, { timeout: 20000 });
ok(await a.$eval("#menubar", m => m.lastElementChild.textContent === "全刷新" && !!m.lastElementChild.querySelector("svg") && m.lastElementChild.previousElementSibling.textContent === "ヘルプ"), "メニューの右端（ヘルプの右）に白紙アイコン付きで表示");
await a.click(B); await until("すでに GitHub の最新版"); ok(!await a.$("dialog[open]"), "最新ならそう知らせる"); ok(await pdfHas(a, "Hello"), "PDF がまだなければ組版する");
f.otherEdit("Hello", "Changed%GitHubの変更\n"); shogatsu("Second"); push("v2"); fs.writeFileSync(file, "手元の変更");
await a.click("#editor .cm-line >> nth=0"); await a.keyboard.press("End"); await a.keyboard.insertText("%編集中");
await a.click(B); await until("全刷新が完了しました。原稿の更新: 2作品（上書き: 未コミットの変更 1件、未送信の原稿 1件）"); ok(!await a.$("dialog[open]"), "確認画面を出さずに完了し、上書きした件数を表示"); await a.screenshot({ path: "/tmp/fullrefresh.png" });
ok(read() === "v2" && sh(path.join(pc, "Papers"), "git", "rev-parse", "HEAD") === sh(gh, "git", "rev-parse", "main"), "GitHub の最新版になった");
const ed = () => a.textContent("#editor"), tex = () => fs.readFileSync(f.tex, "utf8"), remote = () => f.show("Translations/01_kanazawa-formal-grammar/main.tex");
ok((await ed()).includes("%GitHubの変更") && !(await ed()).includes("%編集中") && tex().trim() === remote() && !remote().includes("%編集中"), "開いている原稿も GitHub の最新版になり、送信はしない");
const bk = path.join(f.home, "data/backups/kanazawa/上書き前"); ok(fs.readFileSync(path.join(bk, fs.readdirSync(bk)[0], "main.tex"), "utf8").includes("%編集中") && /控えを開く/.test(await a.textContent("#notice")), "未保存・未送信だった編集は控えに残り、画面に知らせる");
ok(await pdfHas(a, "Changed"), "開いている作品の PDF も新しくなる");
await a.click("#notice >> text=閉じる");
{ const b = await c.newPage(); await b.goto(url("shogatsu")); ok(await pdfHas(b, "Second"), "ほかの作品の PDF は、開いたときに新しくなる"); await b.close(); await a.bringToFront(); }
f.otherEdit("Changed", "Third"); await a.click("#editor .cm-line >> nth=0"); await a.keyboard.press("End"); await a.keyboard.insertText("%未送信");
await a.click("#tb-update"); await until("GitHub の最新版にしました（main.tex）。PDF も新しくしました");
ok((await ed()).includes("Third") && !(await ed()).includes("%未送信") && tex().trim() === remote() && await pdfHas(a, "Third"), "リフレッシュ: 未送信の変更も上書きし、PDF も新しくなる");
ok(fs.readdirSync(bk).some(d => fs.readFileSync(path.join(bk, d, "main.tex"), "utf8").includes("%未送信")) && /控えを開く/.test(await a.textContent("#notice")), "リフレッシュ: 未送信の変更は控えに残る"); await a.click("#notice >> text=閉じる");
const gen = () => fs.readdirSync(path.join(f.home, "data")).join() + fs.readFileSync(path.join(f.home, "works/kanazawa/_ktwbuild/main.log"), "utf8").length + fs.statSync(path.join(f.home, "works/kanazawa/_ktwbuild/main.log")).mtimeMs, g0 = gen();
await a.click("#tb-update"); await until("同じ内容です"); await a.waitForTimeout(800); ok(g0 === gen(), "リフレッシュ: 変更がなく PDF も新しければ、組版しない");
ok(!await a.isDisabled("#tb-update") && !await a.isDisabled(B), "ボタンは再び使える");
await a.click("#menubar >> text=ヘルプ"); await a.waitForSelector(".menu"); await a.keyboard.press("ArrowRight"); await a.waitForTimeout(200); ok(await a.$eval("#menubar", m => m.firstElementChild.classList.contains("open")), "矢印キーでのメニュー移動は従来どおり");
fs.renameSync(path.join(pc, "Papers"), path.join(pc, "x")); await a.keyboard.press("Escape"); await a.click(B); await a.waitForSelector("dialog[open]"); ok(/見つかりません/.test(await a.textContent("dialog")), "フォルダーがなければ場所を示して中止");
ok(!errors.length, "画面の例外なし " + errors.join()); await c.close();
