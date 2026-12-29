#!/usr/bin/env python3
"""Windows 版 exe の動作確認（Linux 上の Wine）。使い方: wine_test.py <配布フォルダー> <sample.tex>
実機の Windows での確認に代わるものではない。"""
import json, os, shutil, struct, subprocess, sys, tempfile, time, base64
pkg_src, tex_src = map(os.path.abspath, sys.argv[1:3])
T = tempfile.mkdtemp(prefix="ktw wine 試験 ")
env = dict(HOME=T, PATH="/usr/bin:/bin", WINEPREFIX=T + "/wp", WINEARCH="win64", LANG="C.UTF-8", LC_ALL="C.UTF-8", WINEDEBUG="-all")
W = "/usr/lib/wine/wine64"
def wine(*a, **k): return subprocess.run([W, *a], env=env, capture_output=True, timeout=180, **k)
wine("wineboot", "-i")
C = T + "/wp/drive_c"
pkg = C + "/配布 フォルダー/KuriTexWork-v1.0"; shutil.copytree(pkg_src, pkg)
n = 0
def ok(name, v, info=""):
    global n
    print("○" if v else "×", name, info if not v else "")
    n += not v
# 偽TeX を標準的な TeX Live の場所へ
tl = C + "/texlive/2026/bin/windows"; os.makedirs(tl)
here = os.path.dirname(os.path.abspath(__file__))
subprocess.run(["go", "build", "-o", tl + "/pdflatex.exe", "main.go"], cwd=here + "/faketex", env={**os.environ, "GOOS": "windows", "CGO_ENABLED": "0"}, check=True)
b = T + "/b"; os.makedirs(b); shutil.copy(tex_src, b + "/main.tex")
for _ in range(2): subprocess.run(["/usr/bin/pdflatex", "-synctex=1", "-interaction=nonstopmode", "main.tex"], cwd=b, capture_output=True)
for e in ("pdf", "synctex.gz", "aux", "log"): shutil.copy(f"{b}/main.{e}", f"{tl}/result.{e}")

r = wine("cmd", "/c", r"C:\配布 フォルダー\KuriTexWork-v1.0\installer\install.bat", input=b"\r\n"); out = r.stdout.decode("utf8", "replace")
users = [d for d in os.listdir(C + "/users") if d != "Public"]; home = f"{C}/users/{users[0]}/KuriTexWork"
ok("install.bat（日本語・空白を含むフォルダーから）", r.returncode == 0 and "インストールが完了しました" in out, out)
ok("インストール先のファイル", all(os.path.exists(home + p) for p in ("/app/kuritexwork-host.exe", "/extension/manifest.json", "/config/contents.json", "/uninstall.bat")))
ok("TeX Live の自動検出", r"C:\texlive\2026\bin\windows" in out, out)
q = wine("reg", "query", r"HKCU\Software\Google\Chrome\NativeMessagingHosts\com.kuritexwork.host").stdout.decode("utf8", "replace")
ok("Native Messaging の登録", "com.kuritexwork.host.json" in q, q)
m = json.load(open(home + "/app/com.kuritexwork.host.json")); man = json.load(open(home + "/extension/manifest.json"))
import hashlib
eid = "".join(chr(97 + int(c, 16)) for c in hashlib.sha256(base64.b64decode(man["key"])).hexdigest()[:32])
ok("接続元を固定IDの拡張機能だけに限定", m["allowed_origins"] == [f"chrome-extension://{eid}/"], m)
conf = home + "/config/contents.json"; s = json.dumps({"contents": [dict(id="mine", title="手元の作品", repository="o/r", directory="d")]}); open(conf, "w").write(s)
wine("cmd", "/c", r"C:\配布 フォルダー\KuriTexWork-v1.0\installer\install.bat", input=b"\r\n")
ok("再インストールで作品設定を上書きしない", open(conf).read() == s)

exe = r"C:\users\%s\KuriTexWork\app\kuritexwork-host.exe" % users[0]
bad = subprocess.run([W, exe, "chrome-extension://aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa/"], env=env, capture_output=True, input=b"", timeout=60)
ok("他の拡張機能からの接続を拒否", bad.returncode != 0 and not bad.stdout)
os.makedirs(home + "/works/kanazawa/図版 一"); shutil.copy(tex_src, home + "/works/kanazawa/main.tex")
class Host:
    def __init__(s): s.p = subprocess.Popen([W, exe, f"chrome-extension://{eid}/", "--parent-window=0"], env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL); s.i = 0; s.done = {}
    def post(s, cmd, **a):
        s.i += 1; d = json.dumps(dict(id=s.i, cmd=cmd, args=a)).encode(); s.p.stdin.write(struct.pack("<I", len(d)) + d); s.p.stdin.flush(); return s.i
    def get(s, i):
        b = {}
        while i not in s.done:
            k = struct.unpack("<I", s.p.stdout.read(4))[0]; assert k <= 1 << 20; x = json.loads(s.p.stdout.read(k))
            if "chunk" in x: b.setdefault(x["id"], b""); b[x["id"]] += base64.b64decode(x["data"])
            elif "progress" not in x: x["bin"] = b.get(x["id"], b""); s.done[x["id"]] = x
        return s.done.pop(i)
    def call(s, cmd, **a): return s.get(s.post(cmd, work="kanazawa", **a))
h = Host()
ok("通信とコンテンツ一覧", [c["title"] for c in h.call("contents")["result"]["contents"]] == [c["title"] for c in json.load(open(pkg_src + "/config/contents.json"))["contents"]] + ["手元の作品"])
d = h.call("read")["result"]; ok("原稿の読み込み", d["text"] == open(tex_src, newline="").read())
t = d["text"].replace("\n", "\r\n") + "% 日本語の追記\r\n"
r = h.call("save", text=t, base=d["hash"]); ok("保存（CRLF・日本語をそのまま保持）", "result" in r and open(home + "/works/kanazawa/main.tex", newline="").read() == t, r)
ok("古い版からの上書きを拒否", h.call("save", text="x", base=d["hash"]).get("error", {}).get("code") == "changed")
base = r["result"]["hash"]
for i in range(30): r = h.call("save", text=t + str(i), base=base); base = r["result"]["hash"]
ok("連続保存（改名による置き換え）30回", open(home + "/works/kanazawa/main.tex", newline="").read() == t + "29")
h.call("draft", text="下書き", base=base); ok("下書き", h.call("read")["result"]["draft"]["text"] == "下書き"); h.call("dropDraft")
ok("登録外の作品・命令を拒否", "error" in h.get(h.post("read", work="..\\..")) and "error" in h.call("exec", program="calc.exe"))
r = h.call("compile", engine="pdflatex"); ok("TeX の起動とPDFの取り込み", r.get("result", {}).get("ok") is True, r)
p = h.call("pdf", have=""); ok("PDF の受け渡し", p["bin"] == open(tl + "/result.pdf", "rb").read(), p.get("error"))
e = h.call("syncEdit", gen=p["result"]["gen"], page=1, x=200, y=140); v = h.call("syncView", gen=p["result"]["gen"], line=e["result"]["line"]); ok("SyncTeX 双方向", e["result"]["found"] and v["result"]["boxes"], (e, v))
r = h.call("save", text="SLOW " + t, base=base); i = h.post("compile", work="kanazawa", engine="pdflatex"); st = home + "/works/kanazawa/started.txt"
for _ in range(100):
    if os.path.exists(st): break
    time.sleep(.1)
h2 = Host(); r2 = h2.call("compile", engine="pdflatex"); ok("別プロセスとの同時組版を防ぐ（ファイルロック）", r2.get("error", {}).get("code") == "busy", r2)
t0 = time.time(); h.post("stop"); r = h.get(i); ok("組版の中断", r["result"]["stopped"] and time.time() - t0 < 10, r)
ok("中断後も正常なPDFを保持", h.call("pdf", have="")["bin"][:4] == b"%PDF")
os.rename(home + "/works/kanazawa", home + "/works/kanazawa-x"); r = h.call("fetchInitial"); os.rename(home + "/works/kanazawa-x", home + "/works/kanazawa"); ok("Git が無い場合の日本語案内", r.get("error", {}).get("code") == "nogit", r)
r = wine("cmd", "/c", r"C:\配布 フォルダー\KuriTexWork-v1.0\installer\install.bat", input=b"\r\n"); ok("実行中の補助プログラムがあっても上書きインストールできる", r.returncode == 0 and "result" in h.call("hello") and open(home + "/works/kanazawa/main.tex", newline="").read() == "SLOW " + t, r.stdout.decode("utf8", "replace"))
pv = home + "/data/previous-version"; shutil.copytree(home + "/extension", pv + "/extension"); shutil.copy(home + "/app/kuritexwork-host.exe", pv)
open(pv + "/extension/app.js", "a").write("//old"); os.remove(home + "/extension/icon16.png"); open(home + "/extension/extra.txt", "w").close()
r = wine(r"C:\users\%s\KuriTexWork\data\previous-version\kuritexwork-host.exe" % users[0], "--restore"); E = home + "/extension/"
ok("実行中でも旧版へ復元できる", r.returncode == 0 and open(E + "app.js").read().endswith("//old") and os.path.exists(E + "icon16.png") and not os.path.exists(E + "extra.txt") and "result" in h.call("hello"), r.stdout.decode("utf8", "replace"))
for x in (h, h2): x.p.stdin.close(); x.p.wait(20)
ok("タブを閉じると補助プログラムが終了", h.p.returncode == 0)
r = wine("cmd", "/c", r"C:\users\%s\KuriTexWork\uninstall.bat" % users[0], input=b"y\r\n\r\n"); q = wine("reg", "query", r"HKCU\Software\Google\Chrome\NativeMessagingHosts\com.kuritexwork.host")
ok("アンインストール（原稿・設定は残る）", not os.path.exists(home + "/app") and not os.path.exists(home + "/extension") and q.returncode != 0 and os.path.exists(home + "/works/kanazawa/main.tex") and os.path.exists(conf), r.stdout.decode("utf8", "replace"))
subprocess.run(["/usr/lib/wine/wineserver", "-k"], env=env); shutil.rmtree(T, ignore_errors=True)
print("失敗", n, "件"); sys.exit(n > 0)
