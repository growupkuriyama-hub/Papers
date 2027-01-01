#!/usr/bin/env python3
"""KuriTexWork だけが新しくなったときの、次の版の JSON を作る。使い方: next_release.py releases/ KuriTexWork の release.json"""
import json, pathlib, sys
d = pathlib.Path(sys.argv[1]); web = json.loads(pathlib.Path(sys.argv[2]).read_text("utf-8"))
last = max((json.loads(p.read_text("utf-8")) for p in d.glob("*.json")), key=lambda r: tuple(map(int, r["version"].split("."))))
a, b, c = map(int, last["version"].split("."))
ver, code = f"{a}.{b}.{c + 1}", last["versionCode"] + 1
if code >= (a * 100 + b + 1) * 100: sys.exit("番号が足りません。KuriLine の次の版を手で作ってください")
notes = [f"左タブの KuriTexWork を、最新の v{web['version']} にしました。"] + list(web.get("notes", []))[:5]
(d / f"{ver}.json").write_text(json.dumps({"version": ver, "versionCode": code, "notes": notes}, ensure_ascii=False, indent=2) + "\n", "utf-8")
print(ver)
