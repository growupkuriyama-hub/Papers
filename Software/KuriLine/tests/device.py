"""adb でエミュレータの画面を操作する道具。利用者と同じように、見えている文字を押す"""
import base64, io, json, re, subprocess, time, urllib.request
import xml.etree.ElementTree as ET


def adb(*a, check=True, binary=False, timeout=120):
    r = subprocess.run(["adb", *a], capture_output=True, timeout=timeout)
    if check and r.returncode:
        raise RuntimeError(f"adb {a}: {r.stdout[-500:]} {r.stderr[-500:]}")
    return r.stdout if binary else r.stdout.decode("utf-8", "replace")


def sh(cmd, **k):
    return adb("shell", cmd, **k)


def nodes():
    for _ in range(12):
        out = adb("exec-out", "uiautomator dump /dev/tty", check=False)
        m = re.search(r"<\?xml.*</hierarchy>", out, re.S)
        if m:
            res = []
            for n in ET.fromstring(m.group(0)).iter("node"):
                x0, y0, x1, y1 = map(int, re.findall(r"-?\d+", n.get("bounds")))
                res.append({"text": n.get("text") or n.get("content-desc") or "", "pkg": n.get("package"), "on": n.get("enabled") == "true", "checked": n.get("checked") == "true", "cls": n.get("class"), "at": ((x0 + x1) // 2, (y0 + y1) // 2)})
            if any("isn't responding" in r["text"] for r in res):  # エミュレータが重いときに出る、ほかのアプリの警告
                w = [r for r in res if r["text"] == "Wait"]
                if w: sh("input tap %d %d" % w[0]["at"])
                time.sleep(3); continue
            return res
        time.sleep(1)
    raise RuntimeError("画面を読み取れません")


def wait(pattern, pkg=None, secs=60, cls=None):
    end = time.time() + secs
    while True:
        ns = nodes()
        for n in ns:
            if re.search(pattern, n["text"]) and (not pkg or re.search(pkg, n["pkg"])) and (not cls or cls in n["cls"]):
                return n
        if time.time() > end:
            shot("timeout")
            raise AssertionError(f"「{pattern}」が出ません。画面: {[n['text'] for n in ns if n['text']]}")
        time.sleep(.7)


def absent(pattern):
    assert not any(re.search(pattern, n["text"]) for n in nodes()), pattern + " が残っています"


def tap(pattern, **k):
    n = wait(pattern, **k)
    sh("input tap %d %d" % n["at"])
    time.sleep(.8)
    return n


def shot(name):
    """成果物を取りに行けない環境からも見られるよう、小さな画像をログに出す（架空のデータだけを使うこと）"""
    from PIL import Image
    im = Image.open(io.BytesIO(adb("exec-out", "screencap", "-p", binary=True))).convert("RGB")
    im.thumbnail((400, 900)); b = io.BytesIO(); im.save(b, "JPEG", quality=45)
    s = base64.b64encode(b.getvalue()).decode()
    print(f"SHOT-BEGIN {name}")
    for i in range(0, len(s), 4000):
        print("SHOT " + s[i:i + 4000])
    print(f"SHOT-END {name}", flush=True)


def version(pkg):
    m = re.search(r"versionName=(\S+)", sh("dumpsys package " + pkg))
    return m and m.group(1)


def settings():
    """「KuriLine設定」のタブへ。v0.5.0 までは「KuriLine」という名前だった"""
    tap("^KuriLine設定$" if any(n["text"] == "KuriLine設定" for n in nodes()) else "^KuriLine$")


def launch(pkg):
    for n in range(4):  # エミュレータのホームが応答遅延で再起動すると、前に出てくることがある。アプリの異常終了とは crashes() で区別する
        sh(f"am start -W -n {pkg}/io.github.growupkuriyama.kuriline.MainActivity"); time.sleep(6)
        if pkg + "/" in sh("dumpsys window | grep mCurrentFocus", check=False): return
        assert not crashes(pkg), crashes(pkg); print("前に出し直します", n, sh("dumpsys window | grep mCurrentFocus", check=False).strip(), flush=True)
    raise AssertionError("アプリが前に出ません")


def crashes(pkg):
    log = sh("logcat -b crash -d", check=False)
    return log[:3000] if pkg in log else ""


class Page:
    """試験用アプリの WebView の中を見る（本番用では開いていない）"""

    def __init__(self, pkg):
        import websocket
        for _ in range(30):
            try:
                pid = sh("pidof " + pkg).split()[0]
                adb("forward", "tcp:9222", "localabstract:webview_devtools_remote_" + pid)
                t = [p for p in json.load(urllib.request.urlopen("http://127.0.0.1:9222/json", timeout=5)) if "/ktw/" in p["url"]]
                self.ws = websocket.create_connection(t[0]["webSocketDebuggerUrl"], suppress_origin=True, timeout=60)
                break
            except Exception as e:
                err = e; time.sleep(1)
        else:
            raise RuntimeError(f"WebView に接続できません: {err}")
        self.n = 0

    def js(self, code):
        self.n += 1
        self.ws.send(json.dumps({"id": self.n, "method": "Runtime.evaluate", "params": {"expression": code, "awaitPromise": True, "returnByValue": True, "userGesture": True}}))
        while True:
            m = json.loads(self.ws.recv())
            if m.get("id") == self.n:
                r = m["result"]
                if "exceptionDetails" in r:
                    raise RuntimeError(json.dumps(r["exceptionDetails"])[:800])
                return r["result"].get("value")

    def until(self, code, secs=60):
        end = time.time() + secs
        while True:
            v = self.js(code)
            if v:
                return v
            if time.time() > end:
                shot("timeout-web")
                raise AssertionError(f"{code} が成り立ちません: " + str(self.js("document.body.innerText.slice(0,800)")))
            time.sleep(.5)

    def explain(self, code, secs=25):
        """code を実行し、その間に投げられた例外（握りつぶされたものも）を表示する"""
        for m in ("Debugger.enable", "Debugger.setPauseOnExceptions"):
            self.n += 1; self.ws.send(json.dumps({"id": self.n, "method": m, "params": {"state": "all"} if "Pause" in m else {}}))
        self.n += 1; self.ws.send(json.dumps({"id": self.n, "method": "Runtime.evaluate", "params": {"expression": code}}))
        end = time.time() + secs; self.ws.settimeout(3); seen = 0
        while time.time() < end and seen < 25:
            try: m = json.loads(self.ws.recv())
            except Exception: continue
            if m.get("method") == "Debugger.paused":
                f = m["params"]["callFrames"][0]; print("EXC", m["params"].get("data", {}).get("description", "")[:600].replace("\n", " | "), f["url"][-30:], f["location"], flush=True); seen += 1
                self.n += 1; self.ws.send(json.dumps({"id": self.n, "method": "Debugger.resume"}))
        self.ws.settimeout(60)
