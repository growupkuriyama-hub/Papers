// バージョン更新の通し試験（GitHub の代わりにローカルの代用リポジトリ）
import fs from "node:fs"; import path from "node:path";
import { setup, url, sh, root } from "./lib.mjs";
const f = setup(path.join(root, "tests/sample")), ok = (v, m) => { console.log(v ? "○" : "×", m); if (!v) process.exitCode = 1; };
const pkg = process.env.KTW_PKG || root, ext = path.join(f.home, "extension"), gh = path.join(f.base, "gh/growupkuriyama-hub/Papers.git"), wc = path.join(f.base, "papers"), D = path.join(wc, "Software/KuriTexWork");
fs.cpSync(path.join(pkg, "extension"), ext, { recursive: true });
sh(f.base, "git", "init", "-q", "--bare", gh); sh(gh, "git", "config", "uploadpack.allowFilter", "true"); sh(gh, "git", "config", "uploadpack.allowAnySHA1InWant", "true"); sh(f.base, "git", "clone", "-q", gh, wc);
// 新しい版 9.0.1 を作る
fs.cpSync(pkg, D, { recursive: true, filter: s => !s.includes("node_modules") });
const rep = (p, a, b) => { const s = fs.readFileSync(p, "utf8"); if (!s.includes(a)) throw Error(p); fs.writeFileSync(p, s.replaceAll(a, b)); };
const cur = JSON.parse(fs.readFileSync(path.join(ext, "manifest.json"))).version;
rep(path.join(D, "extension/manifest.json"), `"version": "${cur}"`, '"version": "9.0.1"'); rep(path.join(D, "src/host/main.go"), `"${cur}"`, '"9.0.1"');
rep(path.join(D, "CHANGELOG_JA.md"), "# 変更履歴", "# 変更履歴\n\n## 9.0.1\n\n- 試験の変更点\n"); fs.writeFileSync(path.join(D, "extension/new.txt"), "new");
{ const p = path.join(D, "config/contents.json"), j = JSON.parse(fs.readFileSync(p)); j.contents.push({ ...j.contents.find(c => c.id === "kanazawa"), id: "added", title: "追加された作品" }); fs.writeFileSync(p, JSON.stringify(j)); } fs.rmSync(path.join(D, "extension/icon16.png")); rep(path.join(D, "extension/manifest.json"), '"16":"icon16.png",', "");
fs.rmSync(path.join(D, "native-host/bin"), { recursive: true }); fs.mkdirSync(path.join(D, "native-host/bin"));
sh(path.join(D, "src/host"), "go", "build", "-o", path.join(D, "native-host/bin/kuritexwork-host"), ".");
sh(D, "node", path.join(pkg, "src/web/release.mjs"), D);
const push = m => { sh(wc, "git", "add", "-A"); sh(wc, "git", "commit", "-qm", m); sh(wc, "git", "push", "-q", "origin", "HEAD:main"); };
const good = fs.readFileSync(path.join(D, "extension/app.js")); fs.appendFileSync(path.join(D, "extension/app.js"), "\n//壊れた"); push("broken");
fs.mkdirSync(path.join(f.profile, "Default"), { recursive: true }); fs.writeFileSync(path.join(f.profile, "Default/Preferences"), JSON.stringify({ extensions: { ui: { developer_mode: true } } })); // 実機と同じく開発者モードをオン
const c = await f.launch(ext); c.on("serviceworker", w => console.log("  SW起動", w.url().slice(-14))); const a = await c.newPage(); await a.goto(url("kanazawa")); const b = await c.newPage(); await b.goto(url("shogatsu"));
for (const p of [a, b]) await p.waitForFunction(() => /全\d/.test(document.getElementById("st-pos").textContent) && document.getElementById("placeholder").hidden);
const type = async (p, t) => { await p.bringToFront(); await p.click("#editor .cm-line >> nth=0"); await p.keyboard.press("End"); await p.keyboard.insertText(t); };
await type(b, "%別タブの未保存"); await type(a, "%こちら"); await a.click("#editor .cm-line >> nth=3");
const state = () => sh(ext, "sh", "-c", "find . -type f | sort | xargs md5sum | md5sum") + sh(f.home, "md5sum", "app/kuritexwork-host");
const s0 = state(), conf = fs.readFileSync(path.join(f.home, "config/contents.json"), "utf8");
await a.click("#tb-upgrade"); await a.waitForSelector("dialog[open]"); await a.screenshot({ path: "/tmp/up.png" }); const t = await a.textContent("dialog");
ok(t.includes("9.0.1") && t.includes("試験の変更点") && t.includes(cur), "新しい版と変更点を表示");
await a.click("dialog button:text-is(\"更新する\")"); await a.waitForFunction(() => /一致しません/.test(document.getElementById("dialog").textContent), null, { timeout: 20000 }).catch(async e => { console.log(await a.textContent("dialog"), "/", await a.textContent("#st-msg"), "/", await b.textContent("#st-msg")); throw e; });
ok(state() === s0, "壊れた版は取り込まず、今の版のまま"); await a.click("dialog[open] >> text=閉じる >> nth=-1");
fs.writeFileSync(path.join(D, "extension/app.js"), good); push("fixed");
await a.click("#tb-upgrade"); await a.waitForSelector("dialog[open]"); await a.click("dialog button:text-is(\"更新する\")");
await a.waitForEvent("close", { timeout: 30000 }); 
for (let i = 0; i < 60 && c.pages().filter(p => p.url().includes("editor.html")).length < 2; i++) await new Promise(r => setTimeout(r, 250));
await new Promise(r => setTimeout(r, 2500));
const ps = c.pages().filter(p => p.url().includes("editor.html")); ok(ps.length === 2 && ps.some(p => p.url().includes("kanazawa")) && ps.some(p => p.url().includes("shogatsu")), "2つのタブが開き直した: " + c.pages().map(p => p.url()));
const na = ps.find(p => p.url().includes("kanazawa")), nb = ps.find(p => p.url().includes("shogatsu"));
ok(await na.evaluate(() => chrome.runtime.getManifest().version) === "9.0.1" && /2|1/.test(cur) && (await Promise.all([na, nb].map(p => p.textContent("#notice")))).join().includes("9.0.1 に更新しました"), "拡張機能・補助プログラムとも新しい版、結果を案内");
ok(fs.existsSync(path.join(ext, "new.txt")) && !fs.existsSync(path.join(ext, "icon16.png")), "追加・削除されたファイルも反映");
ok(fs.readFileSync(f.tex, "utf8").includes("%こちら") && (await nb.textContent("#editor")).includes("%別タブの未保存") && /4行目/.test(await na.textContent("#st-pos")), "原稿・未保存の編集・カーソル位置を維持");
ok(fs.readFileSync(path.join(f.home, "config/contents.json"), "utf8") === conf, "作品設定を変更しない");
await na.click("#menubar >> text=コンテンツ"); await na.waitForSelector(".menu a"); ok((await na.textContent(".menu")).includes("追加された作品"), "更新だけで新しい作品が「コンテンツ」に現れる"); await na.screenshot({ path: "/tmp/menu2.png" }); await na.keyboard.press("Escape");
await na.click("#tb-upgrade"); await na.waitForSelector("dialog[open]"); ok(/最新の版です（9.0.1）/.test(await na.textContent("dialog")), "更新後は「最新」と表示"); await na.screenshot({ path: "/tmp/up2.png" }); await na.click("dialog button");
// 設定だけの変更（版はそのまま）
{ const p = path.join(D, "config/contents.json"), j = JSON.parse(fs.readFileSync(p)); j.contents.push({ ...j.contents.find(c => c.id === "kanazawa"), id: "later", title: "設定だけで追加" }); fs.writeFileSync(p, JSON.stringify(j)); } push("list");
await na.bringToFront(); await na.click("#editor .cm-line >> nth=5"); await na.keyboard.press("End"); await na.keyboard.insertText("%編集中"); await na.click("#tb-upgrade"); await na.waitForSelector("dialog[open]"); const lt = await na.textContent("dialog"); await na.screenshot({ path: "/tmp/list.png" }); await na.click('dialog button:text-is("更新する")');
await na.waitForFunction(() => /作品一覧を更新/.test(document.getElementById("st-msg").textContent)); await na.click("#menubar >> text=コンテンツ"); await na.waitForSelector(".menu a");
ok(/追加: 設定だけで追加/.test(lt) && (await na.textContent(".menu")).includes("設定だけで追加") && (await na.textContent("#editor")).includes("%編集中"), "設定だけの変更も反映され、編集中の原稿はそのまま");
await c.close();
// 旧版へ戻す
const r = sh(f.home, path.join(f.home, "data/previous-version/kuritexwork-host"), "--restore"); ok(r.includes(cur) && state() === s0, "旧版への復元で、更新前と完全に同じ状態に戻る");

