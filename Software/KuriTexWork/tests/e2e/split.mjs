// 分割された原稿（\input）での PDF ⇔ 原稿の往復と編集。
// 実物で試すとき: node split.mjs <原稿フォルダー> <主原稿.tex> <エンジン>
import fs from "node:fs"; import path from "node:path"; import os from "node:os";
import { setup, url, DIR } from "./lib.mjs";
const ok = (v, m) => { console.log(v ? "○" : "×", m); if (!v) process.exitCode = 1; };
let [real, tex = "main.tex", engine = "pdflatex"] = process.argv.slice(2), src = real;
const para = (w, n) => Array.from({ length: n }, (_, i) => `${w}${i + 1} ${"lorem ipsum dolor sit amet ".repeat(2)}`).join("\n\n") + "\n";
if (!real) {
  src = fs.mkdtempSync(path.join(os.tmpdir(), "ktw-split-")); fs.mkdirSync(path.join(src, "sec"));
  fs.writeFileSync(path.join(src, "main.tex"), "\\documentclass{article}\n\\begin{document}\n" + para("Mainword", 3) + "\n\\input{one}\n\\input{sec/two}\n\\end{document}\n");
  fs.writeFileSync(path.join(src, "one.tex"), para("Oneword", 30)); fs.writeFileSync(path.join(src, "sec/two.tex"), para("Twoword", 30));
}
const f = setup(src), cf = path.join(f.home, "config/contents.json"), conf = JSON.parse(fs.readFileSync(cf, "utf8"));
Object.assign(conf.contents.find(c => c.id === "kanazawa"), { tex, pdf: tex.replace(/tex$/, "pdf"), engine }); fs.writeFileSync(cf, JSON.stringify(conf));
const c = await f.launch(), errors = [], a = await c.newPage(); a.on("pageerror", e => errors.push(e.stack)); await a.goto(url("kanazawa"));
const opened = () => a.waitForFunction(() => /全\d/.test(document.getElementById("st-pos").textContent) && document.getElementById("placeholder").hidden);
const msg = () => a.textContent("#st-msg"), until = (re, t = 30000) => a.waitForFunction(s => new RegExp(s).test(document.getElementById("st-msg").textContent), re, { timeout: t });
const line = () => a.$eval("#editor .cm-activeLine", e => e.textContent), cur = () => a.$eval("#tb-file", e => e.value);
const files = () => a.$$eval("#tb-file option", o => o.map(x => x.value)), disk = n => fs.readFileSync(path.join(f.home, "works/kanazawa", n), "utf8");
await opened(); ok((await files()).length > 1 && await a.isVisible("#tb-file"), "切り替え欄: " + (await files()).join(" "));
await a.selectOption("#tb-engine", engine); await a.click("#tb-run"); await until("組版が完了|組版エラー", 180000); ok(/完了/.test(await msg()), await msg());
/** PDF の n ページ目で、条件に合う文字をCtrl+クリックする */
async function click(page, re, nth = 0) {
  await a.fill("#pdf-page", String(page)); await a.press("#pdf-page", "Enter");
  const h = await a.waitForFunction(([p, s, k]) => [...document.querySelectorAll(`.page[data-page-number="${p}"] .textLayer span`)].filter(e => new RegExp(s).test(e.textContent))[k], [page, re, nth], { timeout: 15000 });
  const t = await h.evaluate(e => e.textContent); await h.scrollIntoViewIfNeeded(); await h.click({ modifiers: ["Control"], position: { x: 12, y: 4 } }); return t;
}
if (real) {
  await a.waitForTimeout(1500); const n = +(await a.textContent("#pdf-count")).replace(/\D/g, ""), seen = {}; let hit = 0, all = 0;
  const strip = s => s.replace(/\s/g, "");
  for (let p = 1; p <= n; p++) for (const k of [2, 9]) {
    let t; try { await a.evaluate(() => { document.getElementById("st-msg").textContent = ""; }); t = await click(p, "[ぁ-ん一-龥]{9,}", k); } catch { continue; }
    await until("移動|見つかり|箇所|PDF", 8000).catch(() => {}); all++;
    const word = strip(t).match(/[ぁ-んァ-ヶ一-龥]{5,}/g)?.[0], good = word && strip(disk(await cur())).includes(word) && /移動しました/.test(await msg()), same = word && strip(await line()).includes(word);
    hit += same; (seen[await cur()] ||= [0, 0, 0]); seen[await cur()][0]++; seen[await cur()][1] += !!good; seen[await cur()][2] += !!same;
    if (!good) console.log("  p" + p, t.slice(0, 30), "→", await cur(), await msg());
  }
  console.log("ファイル: [クリック, 正しいファイル, 正しい行]", seen); ok(hit >= all * 0.9, `正しい行 ${hit}/${all}`); await a.screenshot({ path: "/tmp/split.png" });
} else {
  await click(1, "Oneword2"); await until("one.tex .*移動しました"); ok(await cur() === "one.tex" && (await line()).startsWith("Oneword2 "), "PDF → 分割ファイルの該当行: " + await msg());
  await a.keyboard.press("End"); await a.keyboard.insertText("%編集1"); await a.keyboard.press("Home"); await a.keyboard.insertText("%追加\n");
  await click(1, "Mainword2"); await until("原稿 \\d+行目へ移動しました"); ok(await cur() === "main.tex" && (await line()).startsWith("Mainword2 ") && disk("one.tex").includes("%編集1"), "主原稿へ戻る。分割ファイルの編集は保存済み");
  ok(/変更前の原稿/.test(await a.textContent("#st-sync")), "分割ファイルの変更でも、PDF が古いことを表示");
  await click(1, "Oneword5"); await until("対応位置へ移動しました"); ok((await line()).startsWith("Oneword5 "), "組版後に行が増えても、正しい行へ");
  await a.keyboard.press("Control+Enter"); await until("組版が完了"); ok(!await a.textContent("#st-sync"), "分割ファイルを開いたまま組版");
  await a.selectOption("#tb-file", "sec/two.tex"); await a.waitForFunction(() => document.querySelector("#editor").textContent.includes("Twoword1")); await a.click("#editor .cm-line >> nth=4"); 
  await a.evaluate(() => { document.getElementById("st-msg").textContent = ""; }); await a.keyboard.press("Control+'"); await until("PDF \\d+ページへ|PDFの対応"); ok(true, "分割ファイル → PDF: " + await msg());
  await a.keyboard.press("End"); await a.keyboard.insertText("\\undefinedcommand"); await a.keyboard.press("Control+s"); await until("保存しました");
  await a.selectOption("#tb-file", "main.tex"); await a.waitForFunction(() => document.querySelector("#editor").textContent.includes("Mainword1")); await a.click("#tb-run"); await until("組版エラー");
  await a.click("#output li button"); await a.waitForFunction(() => document.getElementById("tb-file").value === "sec/two.tex"); await a.waitForTimeout(300); ok((await line()).includes("\\undefinedcommand"), "エラーから分割ファイルの該当行へ");
  await a.keyboard.press("End"); await a.keyboard.insertText("X未保存"); await a.waitForTimeout(1500); await a.reload(); await opened(); await a.waitForTimeout(500);
  ok(await cur() === "sec/two.tex" && (await a.textContent("#editor")).includes("X未保存") && !disk("sec/two.tex").includes("X未保存"), "開き直すと、同じ分割ファイルと未保存の編集に戻る");
  await a.click("#tb-update"); await until("GitHub の最新版にしました.*PDF も"); ok(!disk("sec/two.tex").includes("undefined") && !(await a.textContent("#editor")).includes("undefined") && !disk("one.tex").includes("編集1"), "リフレッシュは分割ファイルも最新版にする");
  await a.click("#notice >> text=閉じる");
  await a.click("#editor .cm-line >> nth=0"); await a.keyboard.press("End"); await a.keyboard.insertText("%送信"); await a.click("#tb-upload"); await until("反映しました"); ok(f.show(DIR + "/sec/two.tex").includes("%送信"), "分割ファイルの変更を送信: " + await msg());
  await a.screenshot({ path: "/tmp/split.png" });
  await a.goto(url("shogatsu")); await opened(); ok(!await a.isVisible("#tb-file"), "分割されていない作品では、切り替え欄を出さない");
}
ok(!errors.length, "画面の例外なし " + errors.join()); await c.close();
