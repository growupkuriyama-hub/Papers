#!/usr/bin/env python3
"""KuriLine の署名と配布用ファイルの作成。

  sign  UNSIGNED OUT           環境変数の鍵で署名する（KURILINE_KEYSTORE_FILE / KURILINE_KEYSTORE_PASSWORD）
  meta  APK OUTDIR [NOTES]     KuriLine-<版>.apk と KuriLine-<版>.json を、同じ APK から作る
  cert  APK                    署名証明書の SHA-256 を表示する
  missing TAGS_FILE            まだ配布していない版を、古い順に表示する
鍵とパスワードは画面にも引数にも出さない。
"""
import hashlib, json, os, pathlib, re, shutil, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent


def tool(name):
    sdk = pathlib.Path(os.environ["ANDROID_HOME"]) / "build-tools"
    best = max((d for d in sdk.iterdir() if re.fullmatch(r"\d+\.\d+\.\d+", d.name)), key=lambda d: tuple(map(int, d.name.split("."))))
    return str(best / name)


def run(*a):
    return subprocess.run(a, check=True, capture_output=True, text=True).stdout


def cert(apk):
    out = run(tool("apksigner"), "verify", "--print-certs", "--min-sdk-version", "33", apk)
    found = set(re.findall(r"certificate SHA-256 digest: ([0-9a-f]{64})", out))
    if len(found) != 1:
        sys.exit("署名者が1つではありません")
    return found.pop()


def sign(src, dst):
    if not os.environ.get("KURILINE_KEYSTORE_FILE") or not os.environ.get("KURILINE_KEYSTORE_PASSWORD"):
        sys.exit("署名鍵が設定されていません")
    r = subprocess.run([tool("apksigner"), "sign", "--ks", os.environ["KURILINE_KEYSTORE_FILE"], "--ks-type", "PKCS12", "--ks-key-alias", "kuriline",
                        "--ks-pass", "env:KURILINE_KEYSTORE_PASSWORD", "--v1-signing-enabled", "false", "--v2-signing-enabled", "true", "--v3-signing-enabled", "true", "--v4-signing-enabled", "false",
                        "--out", dst, src], capture_output=True, text=True)
    if r.returncode:
        sys.exit("署名できませんでした。鍵のデータかパスワードが正しくありません")  # 詳細は出さない


def meta(apk, outdir, notes=None):
    b = run(tool("aapt2"), "dump", "badging", apk)
    pkg, code, ver = re.search(r"package: name='([^']+)' versionCode='(\d+)' versionName='([^']+)'", b).groups()
    rel = json.loads((ROOT / "releases" / f"{ver}.json").read_text("utf-8"))
    if rel["version"] != ver or rel["versionCode"] != int(code):
        sys.exit("APK の版と releases/ の内容が違います")
    name, out = f"KuriLine-{ver}.apk", pathlib.Path(outdir)
    out.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(apk, out / name)
    data = (out / name).read_bytes()
    (out / f"KuriLine-{ver}.json").write_text(json.dumps({"package": pkg, "version": ver, "versionCode": int(code), "apk": name, "size": len(data), "sha256": hashlib.sha256(data).hexdigest(),
                                                          "certSha256": cert(apk), "commit": os.environ.get("GITHUB_SHA", ""), "notes": rel["notes"]}, ensure_ascii=False, indent=1) + "\n", "utf-8")
    if notes:
        pathlib.Path(notes).write_text("\n".join("- " + n for n in rel["notes"]) + "\n\n自分専用アプリ KuriLine の本番用 APK です。2回目からは、アプリの「GrowUp🌱 バージョン更新」で入ります。\n", "utf-8")


def missing(tags):
    have = set(pathlib.Path(tags).read_text().split())
    rels = [json.loads(p.read_text("utf-8")) for p in (ROOT / "releases").glob("*.json")]
    rels.sort(key=lambda r: tuple(map(int, r["version"].split("."))))
    codes = [r["versionCode"] for r in rels]
    if codes != sorted(set(codes)):
        sys.exit("versionCode は、版の順に必ず大きくしてください")
    done = [i for i, r in enumerate(rels) if f"kuriline-v{r['version']}" in have]
    for r in rels[(done[-1] + 1 if done else 0):]:
        print(r["version"])


if __name__ == "__main__":
    cmd, *args = sys.argv[1:] or ["-h"]
    f = {"sign": sign, "meta": meta, "cert": lambda a: print(cert(a)), "missing": missing}.get(cmd)
    if not f:
        sys.exit(__doc__)
    f(*args)
