// 実ブラウザによる通し試験: KTW_REAL=<原稿フォルダー> node run.mjs
import fs from "node:fs"; import path from "node:path";
import { setup, url, EXT, DIR, sh } from "./lib.mjs";
const results = [];
let cur = "";
const f = setup(process.env.KTW_REAL || path.resolve(import.meta.dirname, "../sample"));
console.log(f.base);
let c = await f.launch();
const errors = [];
const watch = p => { p.on("pageerror", e => errors.push(cur + ": " + e.stack.slice(0, 500))); return p; };
async function open(id) { const p = watch(await c.newPage()); await p.goto(url(id)); return p; }
const ok = (v, m) => { if (!v) throw Error(m); };
async function test(name, fn) {
  cur = name; const t = Date.now();
  try { const note = await fn(); results.push([name, "成功", note || ""]); console.log("○", name, note || "", `${Date.now() - t}ms`); }
  catch (e) { results.push([name, "失敗", e.message]); console.log("×", name, e.stack.split("\n").slice(0, 4).join("\n")); for (const [i, p] of c.pages().entries()) await p.screenshot({ path: `/tmp/fail-${results.length}-${i}.png` }).catch(() => {}); }
}
const msg = p => p.textContent("#st-msg");
const until = (p, re, timeout = 60000) => p.waitForFunction(([s, fl]) => new RegExp(s, fl).test(document.getElementById("st-msg").textContent), [re.source, re.flags], { timeout });
const idle = p => p.waitForFunction(() => document.getElementById("placeholder").hidden && !document.getElementById("tb-find").disabled && /全\d/.test(document.getElementById("st-pos").textContent), null, { timeout: 60000 });
const line = async p => +(await p.textContent("#st-pos")).match(/行の(\d+)行目/)[1];
const disk = () => fs.readFileSync(f.tex, "utf8");
async function compile(p) { await p.evaluate(() => { document.getElementById("st-msg").textContent = ""; }); await p.click("#tb-run"); await until(p, /完了|エラー/, 120000); return msg(p); }
async function goto(p, n) { await p.click("#editor .cm-content"); await p.keyboard.press("Alt+g"); await p.fill(".cm-gotoLine input, .cm-dialog input", String(n)); await p.keyboard.press("Enter"); await p.waitForFunction(n => document.getElementById("st-pos").textContent.includes(`行の${n}行目`), n); }
const endType = async (p, n, s) => { await goto(p, n); await p.focus("#editor .cm-content"); await p.keyboard.press("End"); await p.keyboard.insertText(s); };
async function toPage(p, n) { await p.fill("#pdf-page", String(n)); await p.press("#pdf-page", "Enter"); await p.waitForFunction(n => document.querySelector(`.pdf-scroll:not(.waiting) .page[data-page-number="${n}"] .textLayer span`), n, { timeout: 15000 }); await p.waitForTimeout(400); }
// 表示中の PDF から、原稿内で一意な日本語の文字列とその画面座標を選ぶ
async function pick(p, src, skip = 0) {
  const spans = await p.evaluate(() => { const v = document.getElementById("pdf").getBoundingClientRect(); return [...document.querySelectorAll(".pdf-scroll:not(.waiting) .textLayer span")].filter(s => !s.children.length && s.textContent.trim()).map(s => { const r = s.getBoundingClientRect(), l = Math.max(r.left, v.left + 5), q = Math.min(r.right, v.right - 25); if (q - l < 6) return { x: -1 }; return { t: s.textContent, x: (l + q) / 2, y: r.top + r.height / 2, w: r.width, h: r.height, page: +s.closest(".page").dataset.pageNumber }; }).filter(s => s.x > v.left + 5 && s.x < v.right - 25 && s.y > v.top + 5 && s.y < v.bottom - 25); });
  const packed = src.replace(/\s/g, "");
  const good = spans.filter(s => { const t = s.t.replace(/\s/g, ""); if (t.length < 6 || !/[ぁ-ん]/.test(t)) return false; const i = packed.indexOf(t); return i >= 0 && packed.indexOf(t, i + 1) < 0; });
  return good.length ? { ...good[Math.min(good.length - 1, Math.floor(good.length * (0.3 + skip * 0.2)))], n: good.length } : null;
}

let a;
await test("01 拡張機能の読み込み", async () => {
  const sw = c.serviceWorkers()[0] || await c.waitForEvent("serviceworker", { timeout: 10000 });
  ok(sw.url().includes(EXT), "固定IDではない");
  a = await open("kanazawa"); await idle(a);
  ok(await a.title() === "金澤文法", "タイトル: " + await a.title());
  const all = sh(path.join(f.home, "data/repos/kanazawa.git"), "git", "cat-file", "--batch-all-objects", "--batch-check=%(objecttype)");
  const files = sh(f.home, "find", "works/kanazawa", "-type", "f").split("\n").length;
  ok(all.split("\n").filter(t => t === "blob").length <= files, "対象外の中身を取得した");
  ok(!sh(f.home, "sh", "-c", "grep -rl TOP-SECRET . || true"), "他資料が混入");
  return `ID ${EXT}、対象フォルダーの ${files} ファイルだけを取得`;
});
await test("02 コンテンツメニュー", async () => {
  await a.click("#menubar >> text=コンテンツ"); await a.waitForSelector(".menu a");
  const t = await a.$$eval(".menu > *", l => l.map(e => e.textContent));
  ok(JSON.stringify(t) === JSON.stringify(["金澤文法", "いやな正月"]), t.join());
  await a.screenshot({ path: "/tmp/menu.png" });
  const [n] = await Promise.all([c.waitForEvent("page"), a.click(".menu >> text=いやな正月", { modifiers: ["Control"] })]);
  await n.waitForURL(/id=shogatsu/); await n.close();
  await a.click("#menubar >> text=コンテンツ"); await a.waitForSelector(".menu a");
  const [m] = await Promise.all([c.waitForEvent("page"), a.click(".menu >> text=いやな正月", { button: "middle" })]);
  await m.waitForURL(/id=shogatsu/); await m.close();
  return "作品名だけを表示。Ctrl＋クリックとホイールクリックで新しいタブ";
});
let b;
await test("03 作品選択（未保存の内容を失わない）", async () => {
  await endType(a, 9, "%切替前の編集");
  await a.click("#menubar >> text=コンテンツ"); await a.click(".menu >> text=いやな正月");
  await a.waitForURL(/id=shogatsu/); await idle(a); ok(await a.title() === "いやな正月", await a.title());
  ok(disk().includes("%切替前の編集"), "保存されていない");
  await a.click("#menubar >> text=コンテンツ"); await a.click(".menu >> text=金澤文法");
  await a.waitForURL(/id=kanazawa/); await idle(a);
  for (let i = 0; i < 1; i++) await a.evaluate(() => 0);
});
await test("04 複数タブの独立", async () => {
  b = await open("shogatsu"); await idle(b);
  await endType(b, 4, "タブ二の文。"); await endType(a, 8, "%タブ一");
  await b.keyboard.press("Control+s"); await until(b, /保存しました/);
  await a.focus("#editor .cm-content"); await a.keyboard.press("Control+s"); await until(a, /保存しました/);
  const t2 = fs.readFileSync(path.join(f.home, "works/shogatsu/main.tex"), "utf8");
  ok(t2.includes("タブ二の文。") && !t2.includes("タブ一") && disk().includes("%タブ一") && !disk().includes("タブ二"), "混ざった");
});
await test("05 日本語IME入力（変換イベントの模擬）", async () => {
  await a.bringToFront(); await goto(a, 13); await a.focus("#editor .cm-content"); await a.keyboard.press("End");
  const before = await line(a), cdp = await c.newCDPSession(a);
  for (const s of ["に", "にほ", "にほん", "にほんご"]) { await cdp.send("Input.imeSetComposition", { text: s, selectionStart: s.length, selectionEnd: s.length }); await a.waitForTimeout(60); }
  await cdp.send("Input.imeSetComposition", { text: "日本語", selectionStart: 3, selectionEnd: 3 });
  await a.waitForTimeout(2500); // 変換中に自動バックアップが走っても文字とカーソルが動かないこと
  ok(await line(a) === before, "カーソルが飛んだ");
  await cdp.send("Input.insertText", { text: "日本語" });
  for (const s of ["の", "のぶ", "の文"]) await cdp.send("Input.imeSetComposition", { text: s, selectionStart: s.length, selectionEnd: s.length });
  await cdp.send("Input.insertText", { text: "の文章" });
  await a.keyboard.press("Control+s"); await until(a, /保存しました/);
  const l = disk().split("\n")[12]; ok(l.endsWith("}日本語の文章"), l);
  await a.keyboard.press("Control+z"); await a.keyboard.press("Control+z"); 
  await a.keyboard.press("Control+s"); await a.waitForTimeout(500);
});
await test("06 ローカル保存（GitHubへは書かない）", async () => {
  const h = f.head(); await endType(a, 10, "%保存テスト");
  ok(!disk().includes("%保存テスト"), "保存前に書かれた"); await a.keyboard.press("Control+s"); await until(a, /保存しました/);
  ok(disk().includes("%保存テスト") && f.head() === h, "GitHubが変わった");
});
let src;
await test("08 pdfLaTeX コンパイル", async () => {
  const m = await compile(a); ok(/完了/.test(m), m + (await a.textContent("#output"))); src = disk();
  const m2 = await compile(a); ok(/完了/.test(m2), m2); return `1回目: ${m} ／ 2回目: ${m2}`;
});
await test("09 LuaLaTeX コンパイル（縦書き）", async () => {
  ok(await b.inputValue("#tb-engine") === "lualatex", "作品ごとのエンジン指定"); const m = await compile(b); ok(/完了/.test(m), m + await b.textContent("#output"));
  await b.waitForSelector(".textLayer span"); const s = await b.textContent(".textLayer"); ok(s.replace(/\s/g, "").includes("縦書きの随筆"), s);
  await b.screenshot({ path: "/tmp/tate.png" }); return m;
});
await test("10-11 日本語PDF・約100ページの表示と遅延描画", async () => {
  const n = await a.evaluate(() => document.querySelectorAll(".pdf-scroll:not(.waiting) .page").length); ok(n >= 95, "ページ数 " + n);
  const t = Date.now(); await toPage(a, 60); const dt = Date.now() - t;
  const drawn = await a.evaluate(() => document.querySelectorAll(".pdf-scroll:not(.waiting) .page canvas").length); ok(drawn < 20, "全ページを描画している " + drawn);
  ok(/[ぁ-ん]{3}/.test(await a.textContent('.pdf-scroll:not(.waiting) .page[data-page-number="60"] .textLayer')), "日本語文字層がない");
  return `${n}ページ中 ${drawn} ページだけ描画、60ページへの移動 ${dt}ms`;
});
await test("10b 再組版後も閲覧位置を維持", async () => {
  await a.evaluate(() => { document.querySelector(".pdf-scroll:not(.waiting)").scrollTop += 333; }); await a.waitForTimeout(300);
  const pos = () => a.evaluate(() => { const s = document.querySelector(".pdf-scroll:not(.waiting)"); return [s.scrollTop, s.scrollLeft]; });
  const p0 = await pos(); await compile(a); await a.waitForTimeout(500); const p1 = await pos();
  ok(Math.abs(p0[0] - p1[0]) <= 2, `${p0} → ${p1}`); return `ずれ ${Math.abs(p0[0] - p1[0]).toFixed(1)}px`;
});
await test("10c PDF内文字検索", async () => {
  await a.click("#pdf-search"); await a.fill("#pf-text", "文脈自由"); await a.waitForFunction(() => /\d+ \/ \d+件/.test(document.getElementById("pf-count").textContent), null, { timeout: 30000 });
  await a.waitForTimeout(3000); const n = await a.textContent("#pf-count"); await a.click("#pf-close"); return n;
});
async function edit(p, times, min = 1) {
  let good = 0, exact = 0; const bad = [];
  for (const [pg, k] of times) {
    if (times.done >= min && min > 1) break;
    await toPage(p, pg); await p.waitForTimeout(200); const s = await pick(p, src, k); if (!s) continue;
    await p.evaluate(() => { document.getElementById("st-msg").textContent = ""; });
    await p.keyboard.down("Control"); await p.mouse.click(s.x, s.y); await p.keyboard.up("Control"); await until(p, /原稿/, 10000);
    const n = await line(p), L = src.split("\n"), t = s.t.replace(/\s/g, "");
    const near = L.slice(Math.max(0, n - 2), n + 1).join("").replace(/\s/g, ""); // 前後1行
    good += near.includes(t) ? 1 : 0; if (!near.includes(t)) bad.push(`p${pg}「${t.slice(0, 15)}」→${n}行`);
    exact += L[n - 1].replace(/\s/g, "").includes(t) ? 1 : 0;
    ok(await p.$(".cm-line.sync-flash"), "強調表示なし"); times.done = (times.done || 0) + 1;
  }
  ok(times.done >= min && bad.length === 0, `成功 ${good}/${times.done} ${bad}`); return `${times.done}か所すべて正しい行（同一行 ${exact}）`;
}
await test("12 PDF→原稿 SyncTeX", () => edit(a, Array.from({ length: 48 }, (_, i) => [2 + i * 2, i % 4]), 15));
async function forward(p, lines) {
  let n = 0; const L = src.split("\n");
  for (const want of lines) {
    let i = want; while (!(L[i - 1].length > 60 && /[ぁ-ん]{4}/.test(L[i - 1]) && !/[\\$&]/.test(L[i - 1].slice(0, 40)))) i++;
    await goto(p, i); await p.waitForTimeout(150);
    const box = await p.evaluate(() => { const r = document.querySelector(".cm-activeLine").getBoundingClientRect(); return { x: r.left, y: r.top, w: r.width }; });
    await p.evaluate(() => { document.getElementById("st-msg").textContent = ""; });
    await p.keyboard.down("Control"); await p.mouse.click(box.x + 200, box.y + 12); await p.keyboard.up("Control"); await until(p, /PDF/, 10000);
    ok(!/ありません|古い/.test(await msg(p)), i + "行: " + await msg(p)); await p.waitForTimeout(600);
    const col = +(await p.textContent("#st-pos")).match(/、(\d+)文字目/)[1];
    const got = await p.evaluate(() => { const b = document.querySelector(".sync-box:not(.weak)"); if (!b) return null; const r = b.getBoundingClientRect(), v = document.getElementById("pdf").getBoundingClientRect(); const vis = r.top >= v.top && r.top < v.bottom; const horiz = r.width >= r.height; return { vis, t: [...document.querySelectorAll(".pdf-scroll:not(.waiting) .textLayer span")].filter(s => { const q = s.getBoundingClientRect(), cx = q.left + q.width / 2, cy = q.top + q.height / 2; return horiz ? cy > r.top - 3 && cy < r.bottom + 3 : cx > r.left - 3 && cx < r.right + 3; }).map(s => s.textContent).join("").replace(/\s/g, "") }; });
    ok(got?.vis, i + "行: 強調が画面内にない"); const key = L[i - 1].slice(Math.max(0, col - 3), col + 4).replace(/\s/g, "");
    ok(got.t.includes(key.slice(0, 4)) || got.t.includes(key.slice(-4)) || [...L[i - 1]].filter(x => got.t.includes(x)).length > 20, `${i}行「${key}」が強調範囲にない: ${got.t.slice(0, 60)}`); n++;
  }
  return `${n}か所すべて一致`;
}
await test("13 原稿→PDF SyncTeX", () => forward(a, [120, 400, 900, 1500, 2100, 2600, 2750]));
await test("14 拡大・縮小・回転時の SyncTeX", async () => {
  const out = [];
  await a.click("#menubar >> text=ウィンドウ"); await a.click(".menu >> text=PDFを100%で表示"); await a.waitForTimeout(500);
  for (const steps of [-6, 9, 5]) { for (let i = 0; i < Math.abs(steps); i++) await a.click(steps < 0 ? "#pdf-out" : "#pdf-in"); await a.waitForTimeout(600); out.push(await a.textContent("#pdf-zoom")); await edit(a, Array.from({ length: 45 }, (_, i) => [2 + i * 2, i % 3]), 3); await forward(a, [500, 2000]); }
  await a.click("#pdf-fit"); await a.click("#menubar >> text=ウィンドウ"); await a.click(".menu >> text=PDFを右に回転"); await a.waitForTimeout(800);
  await toPage(a, 30); await a.screenshot({ path: "/tmp/rot.png" }); await edit(a, Array.from({ length: 45 }, (_, i) => [2 + i * 2, i % 3]), 2); await forward(a, [1200]);
  await a.click("#menubar >> text=ウィンドウ"); await a.click(".menu >> text=PDFを左に回転"); await a.waitForTimeout(500);
  return `倍率 ${out.join("・")} と90度回転で確認`;
});
await test("14b 数式上のクリックと、組版後に編集した場合の追従", async () => {
  let m, P = 20;
  for (;;) { m = null;
  for (; P < 70 && !m; P++) { await toPage(a, P); m = await a.evaluate(P => { const v = document.getElementById("pdf").getBoundingClientRect(); for (const s of document.querySelectorAll('.pdf-scroll:not(.waiting) .page[data-page-number="' + P + '"] .textLayer span')) { const r = s.getBoundingClientRect(); if (/^[A-Z=→]$/.test(s.textContent.trim()) && r.top > v.top + 40 && r.bottom < v.bottom - 40) return { x: r.left + r.width / 2, y: r.top + r.height / 2 }; } }, P); }
  P--; ok(m, "数式が見つからない"); await a.evaluate(() => { document.getElementById("st-msg").textContent = ""; }); await a.keyboard.down("Control"); await a.mouse.click(m.x, m.y); await a.keyboard.up("Control"); await until(a, /移動しました/); await a.waitForTimeout(300);
  if (await a.$eval("#tb-file", e => e.hidden || e.value === "main.tex")) break; // 図の中の数式は、図のファイルが開く
  await a.selectOption("#tb-file", "main.tex"); await a.waitForFunction(() => /全\d{4}行/.test(document.getElementById("st-pos").textContent)); P++; }
  const n0 = await line(a); ok(/[\\$]/.test(src.split("\n").slice(n0 - 2, n0 + 1).join("")), `数式のない行 ${n0}`);
  await goto(a, 5); await a.keyboard.press("Home"); await a.keyboard.insertText("%a\n%b\n%c\n"); await a.waitForTimeout(200);
  ok(/変更前/.test(await a.textContent("#st-sync")), "世代の違いを表示していない");
  await toPage(a, P); await a.keyboard.down("Control"); await a.mouse.click(m.x, m.y); await a.keyboard.up("Control"); await a.waitForTimeout(500);
  const n1 = await line(a); ok(n1 === n0 + 3, `追従しない ${n0}→${n1}`);
  await a.focus("#editor .cm-content"); await a.keyboard.press("Control+z"); await a.keyboard.press("Control+s"); await a.waitForTimeout(500); return `数式: 原稿${n0}行目、3行挿入後も${n1}行目へ正しく移動`;
});
await test("15 コンパイルエラーからの復帰", async () => {
  const pdf0 = await a.evaluate(() => document.querySelectorAll(".page").length); await endType(a, 200, "\\sonzaishinai");
  const m = await compile(a); ok(/エラー/.test(m), m); const o = await a.textContent("#output ul"); ok(o.includes("定義されていない命令です: \\sonzaishinai") && o.includes("200行目"), o);
  await a.screenshot({ path: "/tmp/err.png" });
  ok(await a.evaluate(() => document.querySelectorAll(".page").length) === pdf0, "PDFが消えた"); await goto(a, 1);
  await a.click("#output li button"); ok(await line(a) === 200, "エラー行へ移動しない"); await a.click("text=ログを表示"); await a.waitForSelector("#output pre:not([hidden])"); ok((await a.textContent("#output pre")).includes("Undefined control"), "ログ");
  await a.focus("#editor .cm-content"); await a.keyboard.press("Control+z"); const m2 = await compile(a); ok(/完了/.test(m2) && await a.isHidden("#output"), m2); return m2;
});
await test("15b コンパイル中断", async () => {
  await endType(a, 70, "\n\\def\\ktwx{\\ktwx}"); await endType(a, 130, "\\ktwx "); await a.click("#tb-run"); await a.waitForTimeout(2500); ok(await a.$("#tb-run.running"), "停止ボタンになっていない");
  await a.click("#tb-run"); await until(a, /中止しました/, 10000); await a.focus("#editor .cm-content"); await a.keyboard.press("Control+z"); await a.keyboard.press("Control+z"); await a.keyboard.press("Control+s"); await a.waitForTimeout(400);
  ok(!disk().includes("ktwx"), "取り消し残り"); const m = await compile(a); ok(/完了/.test(m), m);
});
await test("10d 検索・置換・正規表現", async () => {
  await a.focus("#editor .cm-content"); await a.keyboard.press("Control+h"); await a.fill(".cm-search input[name=search]", "%保存(テ)スト"); await a.check(".cm-search input[name=re]"); await a.fill(".cm-search input[name=replace]", "%置換$1済");
  await a.click(".cm-search button[name=replaceAll]"); await a.keyboard.press("Escape"); await a.focus("#editor .cm-content"); await a.keyboard.press("Control+s"); await a.waitForTimeout(500); ok(disk().includes("%置換テ済"), "置換されない");
});
await test("16 GitHub同期（送信・取り込み）", async () => {
  const h = f.head(); await a.click("#tb-upload"); await until(a, /反映しました/, 30000);
  ok(sh(f.remote, "git", "rev-parse", "main^") === h, "履歴"); const d = sh(f.remote, "git", "diff", "--name-only", "main^", "main"); ok(d === DIR + "/main.tex", "変更: " + d); ok(f.show(DIR + "/main.tex") === disk().trim(), "内容");
  await a.click("#tb-upload"); await until(a, /同じ内容/, 30000);
  f.otherEdit("\\newtheorem{lemma}[theorem]{補題}", "\\newtheorem{lemma}[theorem]{補題}%GitHub側"); await endType(a, 1500, "%こちら側"); await a.click("#tb-upload"); await until(a, /取り込み、こちらの変更も/, 30000);
  ok(disk().includes("%GitHub側") && disk().includes("%こちら側") && f.show(DIR + "/main.tex") === disk().trim(), "統合"); 
  await a.click("#tb-upload"); await until(a, /同じ内容/, 30000); return "main.tex だけを1コミットで送信。離れた箇所の双方変更は統合";
});
await test("17 Git競合時のデータ保護", async () => {
  f.otherEdit("% 見出し", "% GitHubの問題 見出し");
  const n = disk().split("\n").findIndex(l => l.startsWith("% 見出し")) + 1; await endType(a, n, "%PCの変更"); const h = f.head();
  await a.click("#tb-upload"); await a.waitForSelector("dialog[open]", { timeout: 30000 }); await a.screenshot({ path: "/tmp/conflict.png" });
  ok(f.head() === h && disk().includes("%PCの変更") && !disk().includes("<<<<"), "勝手に変更された");
  await a.click("dialog >> text=両方を原稿に入れて自分で直す"); await a.waitForFunction(() => /両方の内容/.test(document.getElementById("notice").textContent)); const t = disk(); ok(t.includes("GitHubの問題") && t.includes("%PCの変更") && t.includes("<<<<<<<"), "両方の内容がない");
  await a.click("#tb-upload"); await a.waitForSelector("dialog[open]"); ok(/目印/.test(await a.textContent("dialog")), "目印のまま送信しようとした"); await a.click("dialog >> text=閉じる >> nth=-1");
  // 目印を消して解決
  const L = t.split("\n"), i = L.findIndex(l => l.startsWith("<<<<<<<")), j = L.findIndex(l => l.startsWith(">>>>>>>")), eq = L.findIndex(l => l.startsWith("======="));
  for (const k of [j, eq, i]) { await goto(a, k + 1); await a.focus("#editor .cm-content"); await a.keyboard.press("Home"); await a.keyboard.press("Shift+End"); await a.keyboard.press("Delete"); await a.keyboard.press("Delete"); }
  await a.click("#tb-upload"); await until(a, /反映しました/, 30000); const g = f.show(DIR + "/main.tex"); ok(g.includes("GitHubの問題") && g.includes("%PCの変更") && !g.includes("<<<<<<<"), "解決結果");
  ok(f.show(DIR + "/README.md") && f.show("secret.txt") === "TOP-SECRET", "他資料");
});
await test("18 オフライン執筆", async () => {
  fs.renameSync(f.remote, f.remote + ".off"); await a.reload(); await idle(a); await endType(a, 11, "%オフライン"); await a.keyboard.press("Control+s"); await until(a, /保存しました/); const m = await compile(a); ok(/完了/.test(m), m);
  await a.click("#tb-upload"); await a.waitForSelector("dialog[open]", { timeout: 30000 }); const t = await a.textContent("dialog"); await a.click("dialog >> text=閉じる >> nth=-1"); ok(disk().includes("%オフライン"), "消えた"); fs.renameSync(f.remote + ".off", f.remote); return "編集・保存・組版は通常どおり。更新だけがエラー表示";
});
await test("19 同一作品を複数タブで開いた場合", async () => {
  const d = await open("kanazawa"); await d.waitForFunction(() => /閲覧専用/.test(document.getElementById("notice").textContent)); await idle(d);
  const t = disk(); await d.click("#editor .cm-content"); await d.keyboard.insertText("XXXX"); await d.keyboard.press("Control+s"); await d.waitForTimeout(500); ok(disk() === t, "閲覧専用タブから書けた");
  await a.bringToFront(); await endType(a, 11, "%A側"); await d.bringToFront(); await d.click("text=このタブで編集する"); await d.waitForFunction(() => /編集できます/.test(document.getElementById("st-msg").textContent), null, { timeout: 15000 });
  ok(disk().includes("%A側"), "引き継ぎ時に保存されない"); await endType(d, 12, "%D側"); await d.keyboard.press("Control+s"); await until(d, /保存しました/); ok(disk().includes("%A側") && disk().includes("%D側"), "上書き消失");
  ok(/閲覧専用/.test(await a.textContent("#notice")), "元のタブが閲覧専用にならない"); await d.close(); await a.waitForFunction(() => /編集できます/.test(document.getElementById("st-msg").textContent), null, { timeout: 15000 }); await endType(a, 12, "%A再"); await a.keyboard.press("Control+s"); await until(a, /保存しました/); ok(disk().includes("%D側") && disk().includes("%A再"), "再取得後");
});
await test("19b 外部（TeXworks等）での変更の検出", async () => {
  await endType(a, 14, "%画面側"); fs.writeFileSync(f.tex, disk() + "%外部側\n"); await a.keyboard.press("Control+s"); await a.waitForFunction(() => /外で変更/.test(document.getElementById("notice").textContent)); ok(disk().endsWith("%外部側\n") && !disk().includes("%画面側"), "上書きした");
  await a.click("text=ファイルの内容を読み込む"); await until(a, /読み込みました/); await a.waitForTimeout(300); const bk = path.join(f.home, "data/backups/kanazawa"); ok(fs.readdirSync(bk).some(n => n.endsWith(".tex") && fs.readFileSync(path.join(bk, n), "utf8").includes("%画面側")), "画面側の控えがない");
});
await test("07 再起動後の復元（強制終了・未保存含む）", async () => {
  await a.bringToFront(); await a.click("#menubar >> text=フォーマット"); await a.click(".menu >> text=行番号表示"); await a.click("#menubar >> text=フォーマット"); await a.click(".menu >> text=文字を大きく");
  const v = await a.evaluate(() => { const r = document.getElementById("divider").getBoundingClientRect(); return { x: r.left + 2, y: 400 }; }); await a.mouse.move(v.x, v.y); await a.mouse.down(); await a.mouse.move(v.x - 150, v.y, { steps: 5 }); await a.mouse.up();
  await a.click("#pdf-in"); await toPage(a, 45); await a.evaluate(() => { document.querySelector(".pdf-scroll:not(.waiting)").scrollTop += 200; }); await endType(a, 1234, "%未保存の編集"); await a.waitForTimeout(1800);
  const snap = p => p.evaluate(() => ({ pos: document.getElementById("st-pos").textContent, page: document.getElementById("pdf-page").value, zoom: document.getElementById("pdf-zoom").textContent, split: Math.round(document.getElementById("divider").getBoundingClientRect().left), font: getComputedStyle(document.querySelector(".cm-editor")).fontSize, nums: !!document.querySelector(".cm-lineNumbers"), top: Math.round(document.querySelector(".pdf-scroll:not(.waiting)").scrollTop), ed: Math.round(document.querySelector(".cm-activeLine").getBoundingClientRect().top) }));
  const s0 = await snap(a); await a.screenshot({ path: "/tmp/before.png" }); const saved = disk(); ok(!saved.includes("%未保存の編集"), "");
  // ブラウザを強制終了する
  const { spawnSync } = await import("node:child_process"); const closed = new Promise(r => c.on("close", r)); spawnSync("pkill", ["-9", "-f", "--", path.basename(f.base) + "/profile"]); await closed;
  c = await f.launch(); a = await open(""); await a.waitForURL(/id=kanazawa/); await idle(a); await a.waitForFunction(() => document.querySelector(".pdf-scroll:not(.waiting) canvas"), null, { timeout: 20000 }); await a.waitForTimeout(1500); const s1 = await snap(a); await a.screenshot({ path: "/tmp/after.png" });
  for (const k of Object.keys(s0)) ok(typeof s0[k] === "number" ? Math.abs(s0[k] - s1[k]) <= 3 : s0[k] === s1[k], `${k}: ${s0[k]} → ${s1[k]}`);
  ok(/未保存の編集を復元/.test(await msg(a)), await msg(a)); await a.focus("#editor .cm-content"); await a.keyboard.press("Control+s"); await a.waitForTimeout(500); ok(disk().includes("%未保存の編集"), "未保存分が復元されない"); return JSON.stringify(s1);
});
await test("20 日本語・空白を含むパス", async () => { ok(/[^\x00-\x7f]/.test(f.home) && f.home.includes(" "), ""); return "全試験を次の場所で実施: " + f.home.replace(f.base, "…"); });
await test("99 画面スクリプトの例外なし", async () => { ok(!errors.length, errors.join("\n")); });
await c.close();
const bad = results.filter(r => r[1] !== "成功").length;
fs.writeFileSync(path.join(import.meta.dirname, "result.json"), JSON.stringify(results, null, 1));
console.log(`\n${results.length - bad}/${results.length} 成功`);
process.exit(bad ? 1 : 0);
