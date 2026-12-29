// 「全刷新」の通し試験（GitHub の代わりにローカルの代用リポジトリ）
import fs from "node:fs"; import path from "node:path";
import { setup, url, sh, root } from "./lib.mjs";
const f = setup(path.join(root, "tests/sample")), ok = (v, m) => { console.log(v ? "○" : "×", m); if (!v) process.exitCode = 1; };
const gh = path.join(f.base, "gh/growupkuriyama-hub/Papers.git"), user = path.join(f.base, "user"), pc = path.join(user, "Documents/GitHub"), wc = path.join(f.base, "papers");
sh(f.base, "git", "init", "-q", "--bare", gh); sh(f.base, "git", "clone", "-q", gh, wc);
const push = s => { fs.writeFileSync(path.join(wc, "a.tex"), s); sh(wc, "git", "add", "-A"); sh(wc, "git", "commit", "-qm", s); sh(wc, "git", "push", "-q", "origin", "HEAD:main"); };
push("v1"); fs.mkdirSync(pc, { recursive: true });
for (const n of ["Papers", "Research-Library"]) sh(pc, "git", "clone", "-q", `https://github.com/growupkuriyama-hub/${n}.git`);
// 補助プログラムから見た利用者のフォルダーを、試験用に差し替える
const exe = path.join(f.home, "app/kuritexwork-host"), real = exe + "-real"; fs.renameSync(exe, real);
fs.writeFileSync(exe, `#!/bin/sh\nHOME='${user}' exec '${real}' "$@"\n`, { mode: 0o755 });
const c = await f.launch(), errors = [], a = await c.newPage(); a.on("pageerror", e => errors.push(e.stack)); await a.goto(url("kanazawa"));
await a.waitForFunction(() => /全\d/.test(document.getElementById("st-pos").textContent) && document.getElementById("placeholder").hidden);
const file = path.join(pc, "Papers/a.tex"), read = () => fs.readFileSync(file, "utf8"), B = "#menubar >> text=全刷新";
const until = re => a.waitForFunction(s => new RegExp(s).test(document.getElementById("st-msg").textContent), re, { timeout: 20000 });
ok(await a.$eval("#menubar", m => m.lastElementChild.textContent === "全刷新" && !!m.lastElementChild.querySelector("svg") && m.lastElementChild.previousElementSibling.textContent === "ヘルプ"), "メニューの右端（ヘルプの右）に白紙アイコン付きで表示");
await a.click(B); await until("すでに GitHub の最新版"); ok(!await a.$("dialog[open]"), "最新なら確認なしで知らせる");
push("v2"); fs.writeFileSync(file, "手元の変更");
await a.click("#editor .cm-line >> nth=0"); await a.keyboard.press("End"); await a.keyboard.insertText("%編集中");
await a.click(B); await a.waitForSelector("dialog[open]"); const t = await a.textContent("dialog"); await a.screenshot({ path: "/tmp/fullrefresh.png" });
ok(/新しい変更 1件/.test(t) && /未コミットの変更 1件/.test(t) && t.includes("a.tex") && /すでに最新/.test(t), "届く変更と破棄される変更を表示");
await a.click("dialog >> text=キャンセル"); await a.waitForTimeout(300); ok(read() === "手元の変更", "キャンセルなら何も変えない");
await a.click(B); await a.waitForSelector("dialog[open]"); await a.click('dialog button:text-is("全刷新する")'); await until("全刷新が完了");
ok(read() === "v2" && sh(path.join(pc, "Papers"), "git", "rev-parse", "HEAD") === sh(gh, "git", "rev-parse", "main"), "GitHub の最新版になった");
ok((await a.textContent("#editor")).includes("%編集中") && !await a.isDisabled("#tb-update") && !await a.isDisabled(B), "編集中の原稿はそのまま、ボタンは再び使える");
await a.click("#menubar >> text=ヘルプ"); await a.waitForSelector(".menu"); await a.keyboard.press("ArrowRight"); await a.waitForTimeout(200); ok(await a.$eval("#menubar", m => m.firstElementChild.classList.contains("open")), "矢印キーでのメニュー移動は従来どおり");
fs.renameSync(path.join(pc, "Papers"), path.join(pc, "x")); await a.keyboard.press("Escape"); await a.click(B); await a.waitForSelector("dialog[open]"); ok(/見つかりません/.test(await a.textContent("dialog")), "フォルダーがなければ場所を示して中止");
ok(!errors.length, "画面の例外なし " + errors.join()); await c.close();
