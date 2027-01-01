#!/usr/bin/env python3
"""試験用アプリで、v0.1.0 から最新版への更新と、取り込み・検索・同期を最初から最後まで通す。
使い方: e2e.py DIR 新しい版   DIR に old.apk new.apk（同じ鍵） other-key.apk（別の鍵の新版） other-app.apk（別のアプリ）を置く
"""
import base64, hashlib, json, pathlib, re, sys, threading, time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from device import Page, absent, adb, crashes, launch, nodes, sh, shot, tap, version, wait

PKG, D, NEW = "io.github.growupkuriyama.kuriline.trial", pathlib.Path(sys.argv[1]), sys.argv[2]
INFO = json.loads((pathlib.Path(__file__).parent.parent / f"releases/{NEW}.json").read_text("utf-8"))
APK = {k: (D / (k + ".apk")).read_bytes() for k in ("old", "new", "other-key", "other-app")}
mode, asked = "none", []


def rel(tag, *names, draft=False, pre=False):
    return {"tag_name": tag, "draft": draft, "prerelease": pre, "assets": [{"name": n, "state": "uploaded"} for n in names]}


def serve_apk():
    if mode in ("other-key", "other-app"): return APK[mode]
    if mode == "downgrade": return APK["old"]
    if mode == "broken": return APK["new"][:len(APK["new"]) // 2]  # ハッシュは合うが、APK として壊れている
    return APK["new"]


class Hub:
    """非公開リポジトリのまね。KEY 以外の鍵、公開設定、割り込みを試せる"""
    KEY = "github_pat_" + "Ab3dEf7hJk" * 3
    OUT = {"Me/SYNC.md": "大事な記録", "papers/a": "文献"}  # 触ってはいけない所
    private, wide, commits, trees, parent, head = True, False, {"first": dict(OUT)}, {}, {}, "first"

    @staticmethod
    def sha(s): b = s.encode(); return hashlib.sha1(b"blob %d\0" % len(b) + b).hexdigest()

    @classmethod
    def files(c): return {k[14:]: v for k, v in c.commits[c.head].items() if k.startswith("KuriLine-Data/")}

    @classmethod
    def outside(c): return {k: v for k, v in c.commits[c.head].items() if not k.startswith("KuriLine-Data/")}

    @classmethod
    def set(c, m): k = f"c{len(c.commits)}"; c.commits[k] = {**{"KuriLine-Data/" + a: b for a, b in m.items()}, **c.OUT}; c.head = k

    @classmethod
    def call(c, method, path, auth, q):
        if auth != "Bearer " + c.KEY: print("架空の鍵が違う", repr(auth), flush=True); return 401, {}
        if path == "/repos/growupkuriyama-hub/KuriTexWork-Comments": return (200 if c.wide else 404), {}
        r = "/repos/growupkuriyama-hub/Research-Library"; assert path.startswith(r), path
        p = path[len(r):].split("?")[0]
        if p == "": return 200, {"full_name": r[7:], "private": c.private}
        if p == "/git/ref/heads/main": return (200, {"object": {"sha": c.head}}) if c.head else (409, {})
        if method == "GET" and p.startswith("/git/trees/dir-"): return 200, {"tree": [{"path": k[14:], "type": "blob", "sha": c.sha(v)} for k, v in c.commits[p[15:]].items() if k.startswith("KuriLine-Data/")]}
        if method == "GET" and p.startswith("/git/trees/"): return 200, {"tree": [{"path": k, "type": "tree", "sha": "dir-" + p[11:]} for k in {k.split("/")[0] for k in c.commits[p[11:]]}]}
        if method == "GET" and p.startswith("/git/commits/"): return 200, {"tree": {"sha": "T" + p[13:]}}
        if p == "/git/trees":
            m = dict(c.commits[q["base_tree"][1:]])
            for e in q["tree"]:
                if "content" in e: m[e["path"]] = e["content"]
                else: assert e["sha"] is None; m.pop(e["path"])
            k = f"t{len(c.trees)}"; c.trees[k] = m; return 201, {"sha": k}
        if p == "/git/commits": k = f"n{len(c.commits)}"; c.commits[k] = c.trees[q["tree"]]; c.parent[k] = q["parents"][0]; return 201, {"sha": k}
        if p == "/git/refs/heads/main":
            assert q["force"] is False
            if c.parent[q["sha"]] != c.head: return 422, {}
            c.head = q["sha"]; return 200, {}
        raise AssertionError(method + path)


class H(BaseHTTPRequestHandler):
    def log_message(self, *a): pass

    def api(self):
        n = int(self.headers.get("Content-Length") or 0); q = json.loads(self.rfile.read(n)) if n else None
        code, j = Hub.call(self.command, self.path[4:], self.headers.get("Authorization"), q); b = json.dumps(j).encode()
        self.send_response(code); self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)

    do_POST = do_PUT = do_PATCH = api

    def do_GET(self):
        if self.path.startswith("/api/"): return self.api()
        asked.append(self.path); body = b""; code = 200; cut = 0
        if self.path.startswith("/releases"):
            page = int(re.search(r"[?&]page=(\d+)", self.path).group(1))
            others = [rel(f"ktw-v9.{i}.0", "KuriLine-9.9.9.apk", "KuriLine-9.9.9.json") for i in range(97)] + [
                rel("kuriline-v0.9.0", "KuriLine-0.9.0.apk", "KuriLine-0.9.0.json", draft=True), rel("kuriline-v0.8.0", "KuriLine-0.8.0.apk", "KuriLine-0.8.0.json", pre=True), rel("kuriline-v0.7.0", "KuriLine-0.7.0.apk")]
            mine = [rel("kuriline-v0.1.0", "KuriLine-0.1.0.apk", "KuriLine-0.1.0.json"), rel(f"kuriline-v{NEW}", f"KuriLine-{NEW}.apk", f"KuriLine-{NEW}.json")]
            if mode == "error": code = 500
            elif mode == "limit": code = 403
            else: body = json.dumps(others if page == 1 else mine if page == 2 and mode != "others" else []).encode()
        elif self.path == f"/download/kuriline-v{NEW}/KuriLine-{NEW}.json":
            a = serve_apk()
            body = json.dumps({"package": "app.other" if mode == "other-meta" else PKG, "version": NEW, "versionCode": INFO["versionCode"], "apk": f"KuriLine-{NEW}.apk", "size": len(a), "sha256": hashlib.sha256(a).hexdigest(),
                               "notes": INFO["notes"]}).encode()
        elif self.path == f"/download/kuriline-v{NEW}/KuriLine-{NEW}.apk":
            body = serve_apk()
            if mode == "flipped": body = body[:5000] + bytes([body[5000] ^ 1]) + body[5001:]
            if mode in ("cut", "slow"): cut = len(body) // 3
        else: code = 404
        self.send_response(code); self.send_header("Content-Length", str(len(body))); self.end_headers()
        try:
            if mode == "slow":
                for i in range(0, len(body), 65536): self.wfile.write(body[i:i + 65536]); time.sleep(.3)
            elif cut: self.wfile.write(body[:cut]); self.wfile.flush(); self.connection.close()
            else: self.wfile.write(body)
        except OSError: pass


threading.Thread(target=ThreadingHTTPServer(("0.0.0.0", 8099), H).serve_forever, daemon=True).start()
ok = lambda t: print("OK", t, flush=True)
GROW, LEFT, RIGHT = "^GrowUp🌱 バージョン更新$", "^KuriTexWork$", "^KuriLine$"
WORK = "grammar-derivative"
POS = f"JSON.parse(localStorage.getItem('ktw-pos-{WORK}'))"
READY = "!document.querySelector('#view').hidden && !!document.querySelector('.page canvas') && /^\\d+ \\/ \\d+$/.test(document.querySelector('#page').textContent)"


def grow(m, expect, start=True):
    global mode
    mode = m; tap(GROW)
    if start: tap("ダウンロードして更新")
    wait(expect); absent("^インストール$"); tap("^閉じる$")
    assert version(PKG) == "0.1.0"


def same(a, b): return a and b and a["page"] == b["page"] and abs(a["frac"] - b["frac"]) < .02 and str(a["scale"]) == str(b["scale"])


if len(sys.argv) > 3:  # 取り込み・検索・同期だけを、最新版で素早く試す
    import line_flow
    adb("install", str(D / "new.apk")); launch(PKG); (line_flow.auto_flow(PKG, D, Hub) if sys.argv[3] == "auto" else line_flow.run(PKG, Hub, D)); assert not crashes(PKG), crashes(PKG); print("すべて合格"); sys.exit()
# ---- 初版 ----
adb("install", str(D / "old.apk")); launch(PKG)
assert version(PKG) == "0.1.0"
wait(GROW); wait("^鍵$"); wait("試験 v0.1.0"); w = Page(PKG)
w.until("document.querySelectorAll('#works button').length > 5"); shot("01-left"); ok("左タブに作品一覧、共通の GrowUp、鍵、版番号")
assert w.js("getComputedStyle(document.querySelector('#home>header')).display") == "none" and "v0.1.0" in w.js("document.querySelector('#shell').textContent"); ok("見出しが二重に出ない")
assert w.js("typeof window.Android === 'undefined' && Object.keys(window).every(k => !/kuriline|bridge/i.test(k))"); ok("ページから端末を操作する入口がない")
assert w.js("fetch('https://example.com/').then(() => 'open', () => 'blocked')") == "blocked" and w.js("fetch('/etc/x').then(r => r.status)") == 404; ok("決めた場所以外へ通信できない")
tap("^鍵$"); w.until("document.querySelector('#dlg').open"); w.js("[...document.querySelectorAll('#btns button')].find(b => b.textContent === 'やめる').click()"); ok("下の「鍵」が働く")

PDF = int(w.js("navigator.userAgent").split("Chrome/")[1].split(".")[0]) >= 128
if PDF:
    print("通信", w.js("fetch('https://raw.githubusercontent.com/growupkuriyama-hub/Papers/main/misc/grammar-derivative/main.pdf').then(async r => r.status + ' ' + (await r.arrayBuffer()).byteLength, e => e.message)"))
    w.js(f"location.hash = '{WORK}'")
    try: w.until(READY, 60)
    except AssertionError:
        print("保存", w.js("caches.open('kuritexwork-pdf').then(c => c.keys()).then(k => k.length)")); w.js("location.hash = ''"); time.sleep(2); w.explain(f"location.hash = '{WORK}'"); raise
    time.sleep(2)
    w.js("document.querySelector('#plus').click()"); time.sleep(1.5)
    w.js("(() => { const s = document.querySelector('.scroll'); s.scrollTop = s.scrollHeight * .55; })()"); time.sleep(2)
    p0 = w.js(POS); assert p0 and p0["page"] > 1, p0; shot("02-pdf"); absent(GROW); ok(f"PDF の取得と表示、拡大、移動 {p0}")
    tap(RIGHT); wait("LINEを開く"); wait(GROW); time.sleep(1); shot("03-right"); tap(LEFT); time.sleep(1.5); w.js("document.querySelector('.scroll').dispatchEvent(new Event('scroll'))"); time.sleep(1)
    assert same(p0, w.js(POS)), w.js(POS); ok("右へ行って戻っても、同じページと倍率")
    sh("settings put system accelerometer_rotation 0; settings put system user_rotation 1"); time.sleep(3); shot("04-landscape"); sh("settings put system user_rotation 0"); time.sleep(3)
    w.js("document.querySelector('.scroll').dispatchEvent(new Event('scroll'))"); time.sleep(1); p1 = w.js(POS); assert p1["page"] == p0["page"], (p0, p1); ok("画面の回転でページが変わらない")
    tap(RIGHT); sh("input keyevent HOME"); time.sleep(2); sh("am kill " + PKG); time.sleep(1); assert not sh("pidof " + PKG, check=False).strip(); launch(PKG)
    wait("LINEを開く"); tap(LEFT); w = Page(PKG); w.until(READY); time.sleep(2); p2 = w.js(POS); assert p2["page"] == p0["page"] and abs(p2["frac"] - p1["frac"]) < .03, (p1, p2); ok("アプリが裏で終わっても、右タブと読んでいた作品に戻る")
    sh("input keyevent BACK"); w.until("!document.querySelector('#home').hidden"); wait(GROW); ok("戻る操作で一覧へ")
else:  # Android 14 のエミュレータは WebView が古く、PDF.js が動かない。案内が出ることと、保存した内容が残ることを確かめる
    wait("Android System WebView.*更新が必要"); ok("WebView が古いときの案内")
    w.js(f"location.hash = '{WORK}'"); w.until("document.querySelector('#dlg').open"); w.js("document.querySelector('#btns button').click()"); w.until("!document.querySelector('#home').hidden")
    w.js(f"localStorage.setItem('ktw-pos-{WORK}', JSON.stringify({{page: 3, frac: .5, left: 0, scale: 1.5}}))"); assert w.js("caches.open('kuritexwork-pdf').then(c => c.keys()).then(k => k.length)") == 1; time.sleep(3)

tap(RIGHT); tap("LINEを開く"); wait("LINE が見つかりません"); tap("^閉じる$"); ok("LINE がないときの案内")
off = [n["text"] for n in nodes() if "対応予定" in n["text"]]; assert len(off) == 3 and not any(n["on"] for n in nodes() if "対応予定" in n["text"]); ok("未実装のボタンは押せない")
tap("同期対象管理"); tap("^追加$"); wait("同期対象を追加"); tap("相手やトークの名前", cls="EditText"); sh("input text Kakuu%sTaro"); tap("^登録$"); wait("Kakuu Taro"); wait("端末のみ"); shot("05-targets"); tap("^閉じる$")
tap(" 設定$"); n = tap("未読のトーク"); assert n["checked"]; assert not wait("未読のトーク")["checked"]; wait("KuriTexWork: v"); shot("06-settings"); tap("^閉じる$"); ok("架空の対象者と設定を保存")

# ---- 更新してはいけない場合 ----
grow("others", "まだ配布されている版がありません", False); assert any("page=2" in a for a in asked); ok("他作品・下書き・プレリリース・配布物不足を選ばない（2ページ目まで確認）")
grow("error", "GitHub から取得できませんでした", False); grow("limit", "上限に達しています", False); ok("取得失敗を区別して知らせる")
sh("svc wifi disable; svc data disable"); time.sleep(4); grow("good", "通信できませんでした", False); sh("svc wifi enable; svc data enable"); time.sleep(8); ok("通信なし")
grow("other-meta", "別のアプリの更新情報", False); ok("別アプリの更新情報を拒む")
grow("cut", "通信できませんでした"); ok("途中で切れた取得")
grow("flipped", "SHA-256"); ok("破損を拒む"); grow("broken", "壊れています"); ok("APK として壊れたものを拒む")
grow("other-key", "署名が今のアプリと一致しません"); shot("07-other-key"); ok("別の署名を拒む"); grow("other-app", "別のアプリのファイル"); ok("別のアプリを拒む"); grow("downgrade", "古い版"); ok("古い版を拒む")
mode = "slow"; tap(GROW); wait(f"更新先: v{NEW}"); shot("08-offer"); tap("ダウンロードして更新"); tap("^やめる$"); wait("更新をやめました"); tap("^閉じる$"); assert version(PKG) == "0.1.0"; ok("ダウンロードの中止")

# ---- 許可 → 取り消し → 更新 ----
mode = "good"; tap(GROW); tap("ダウンロードして更新"); wait("最初の1回だけ"); shot("09-permission"); tap("設定を開く"); wait(".", pkg="settings"); shot("10-settings-screen")
sh(f"appops set {PKG} REQUEST_INSTALL_PACKAGES allow"); sh("input keyevent BACK")
INST = "packageinstaller"
wait("^(Update|更新)$", pkg=INST); shot("11-installer"); ok("許可して戻ると、続きから確認画面が開く")
tap("^(Cancel|キャンセル)$", pkg=INST); wait("取り消されました"); wait("何も変えていません"); tap("^閉じる$"); assert version(PKG) == "0.1.0"; ok("確認画面での取り消し")
tap(GROW); tap("ダウンロードして更新"); tap("^(Update|更新)$", pkg=INST)
for _ in range(60):
    if version(PKG) == NEW: break
    time.sleep(1)
assert version(PKG) == NEW; time.sleep(3); launch(PKG)
wait("更新できました"); wait(f"v0.1.0 から v{NEW}"); wait("同じであることを確認"); shot("12-updated"); tap("^閉じる$"); ok("上書き更新と、結果の表示")

# ---- 更新後 ----
wait(f"試験 v{NEW}"); RIGHT = "^KuriLine設定$"; tap("^KuriLine$"); wait("LINE が見つかりません"); tap("^閉じる$"); wait("全刷新"); ok("「KuriLine」は画面を替えずに、すぐ LINE を開こうとする"); tap(RIGHT); wait(f"KuriLine v{NEW}"); wait("登録したトーク: 1 件"); absent("^📋"); shot("13-right-after"); tap(" 設定$"); assert not wait("未読のトーク")["checked"]; tap("^閉じる$"); ok("右: 新版の表示、対象者と設定が残る")
tap(GROW); wait("すでに最新版です"); tap("^閉じる$"); ok("右から押して最新版")
tap(LEFT); w = Page(PKG); w.until("(document.querySelector('#shell')?.textContent || '').includes('v" + NEW + "')"); shot("14-left-after"); ok("左: 新版の表示")
tap(GROW); wait("すでに最新版です"); tap("^閉じる$"); ok("左から押して最新版")
if PDF:
    sh("svc wifi disable; svc data disable"); time.sleep(4); w.js(f"location.hash = '{WORK}'"); w.until(READY); time.sleep(2.5); w.js("document.querySelector('.scroll').dispatchEvent(new Event('scroll'))"); time.sleep(1)
    p3 = w.js(POS); assert p3["page"] == p2["page"] and abs(p3["frac"] - p2["frac"]) < .03 and str(p3["scale"]) == str(p2["scale"]), (p2, p3); shot("15-pdf-after"); ok("通信なしで、更新前と同じ PDF・ページ・倍率")
else:
    assert w.js(POS)["page"] == 3 and w.js("caches.open('kuritexwork-pdf').then(c => c.keys()).then(k => k.length)") == 1; ok("更新後も、保存した PDF と読んだ位置のデータが残る")
sh("svc wifi enable; svc data enable"); time.sleep(5)
if PDF:
    want = w.js("caches.open('kuritexwork-pdf').then(async c => { const b = await (await c.match((await c.keys())[0])).arrayBuffer(); return b.byteLength + ' ' + [...new Uint8Array(await crypto.subtle.digest('SHA-256', b))].map(x => x.toString(16).padStart(2, '0')).join(''); })")
    adb("install", str(D / "fakeline.apk")); tap(r"^PDFを\s*送る$"); wait("にせの送り先"); shot("16-share"); tap("にせの送り先"); got = wait("^受け取り ")["text"]; assert ".pdf " in got and want in got, (want, got)
    sh("input keyevent BACK"); time.sleep(2); sh("pm uninstall jp.naver.line.android"); launch(PKG); w = Page(PKG); w.until(READY); ok("「PDFを送る」で、選んだアプリに同じ PDF が届く")
    w.js("location.hash = ''"); w.until("!document.querySelector('#home').hidden")
tap(LEFT); wait("全刷新"); assert sum(n["text"].startswith("GrowUp🌱 バージョン更新") for n in nodes()) == 1; shot("20-left-new"); ok("左タブの「全刷新」が使え、GrowUp は二重にならない")
import line_flow; line_flow.run(PKG, Hub, D)
assert not crashes(PKG), crashes(PKG); ok("アプリの異常終了なし")
print("すべて合格")
