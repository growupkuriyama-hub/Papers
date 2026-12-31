"""履歴の取り込み → 重複なし → 差分 → 検索 → 非公開リポジトリへの同期。会話はすべて架空"""
import json, re, time
from device import adb, nodes, sh, shot, tap, wait

HEAD = "[LINE] 架空 花子とのトーク履歴\n保存日時：2026/12/30 01:00\n\n"
DAY1 = "2026/11/30(月)\n21:00\t架空 花子\tこんばんは😀 ひみつの相談です\n21:00\t栗山\tはい\n21:00\t栗山\tはい\n21:05\t架空 花子\t\"二行の\n話です\"\n"
DAY2 = "\n2026/12/01(火)\n00:01\t栗山\tおはよう 三角鉛筆の話\n10:00\t架空 花子\tまちがい\n"
NEXT = DAY2.replace("まちがい", "なおした") + "10:01\t架空 花子\t[スタンプ]\n10:02\t架空 花子がメッセージの送信を取り消しました\n10:03\t栗山\t50%引き_セール\n"
ok = lambda t: print("OK", t, flush=True)


def put(d, name, text):
    p = d / name; p.write_text(text, "utf-8"); adb("push", str(p), "/sdcard/Download/" + name); sh(f"content call --uri content://media --method scan_volume --arg external_primary", check=False); time.sleep(3)


def pick(name):
    tap("履歴を取り込む"); wait("トーク履歴を送信"); tap("保存したファイルから"); time.sleep(3); tap(name, pkg="documentsui"); time.sleep(1)


def share(name):
    """ファイルアプリから、ほかのアプリとして KuriLine に共有する（LINE の代わり）"""
    sh("am force-stop com.google.android.documentsui"); sh("am start -W -n com.google.android.documentsui/com.android.documentsui.files.FilesActivity"); time.sleep(3)
    n = wait(name, pkg="documentsui"); sh("input swipe %d %d %d %d 1200" % (*n["at"], *n["at"])); time.sleep(1.5)
    tap("^(Share|共有)$", pkg="documentsui"); time.sleep(3); 
    for _ in range(5):  # 送り先が画面の下に隠れていれば、上へ送る
        if any(n["text"] == "KuriLine 試験" for n in nodes()): break
        sh("input swipe 540 2000 540 900 400"); time.sleep(1.5)
    shot("21-share"); tap("^KuriLine 試験$")


def back_home(pkg):
    sh(f"am start -W -n {pkg}/io.github.growupkuriyama.kuriline.MainActivity"); time.sleep(3); tap("^KuriLine$")


def sync(expect):
    tap("GitHubへ同期"); tap("^送る$", secs=90); wait(expect, secs=90)


def auto_flow(pkg, d, hub):
    """自動記録。にせの LINE を使う。uiautomator は画面を読むサービスを一時的に止めるので、記録中は画面を調べない"""
    base = "io.github.growupkuriyama.kuriline.auto."; note, screen = f"{pkg}/{base}LineNotes", f"{pkg}/{base}LineScreen"
    put(d, "talk2.txt", HEAD + NEXT); back_home(pkg); pick("talk2.txt"); wait("追加: "); tap("^閉じる$"); back_home(pkg)
    adb("install", str(d / "fakeline.apk")); sh("pm grant jp.naver.line.android android.permission.POST_NOTIFICATIONS")
    fake = "am start -W -n jp.naver.line.android/fake.Main"
    tap("^💚 LINEを開く$"); time.sleep(5); back_home(pkg); tap("^🧪"); wait("たまった記録: 0 件"); assert sum(n["text"].startswith("オフ") for n in nodes()) == 2; shot("30-auto-off"); ok("自動記録は最初はオフで、LINE を開いても何もたまらない")
    tap("^A. 届いた通知"); wait("LINE 以外の通知を中身を見ずに捨てます"); tap("^オンにする$"); wait("許可の画面を開く"); tap("^B. 開いたトーク"); wait("断言できません"); tap("^オンにする$"); time.sleep(1); shot("31-auto-on")
    sh(f"cmd notification allow_listener {note}"); sh(f"settings put secure enabled_accessibility_services {screen}; settings put secure accessibility_enabled 1"); time.sleep(6)
    def state(tag):
        a = sh("dumpsys accessibility", check=False); q = sh("cmd package query-services --brief -a android.accessibilityservice.AccessibilityService", check=False)
        print("報告", tag, "一覧の数", re.findall(r"installedServiceCount=(\d+)", a), "接続", re.findall(r"(?:Bound|Binding|Crashed|Enabled) services:.{0,160}", a), "パッケージ側", "LineScreen" in q, "PID", sh(f"pidof {pkg}", check=False).strip(), flush=True)
    def rebind():
        sh("settings put secure enabled_accessibility_services ''"); time.sleep(2); sh(f"settings put secure enabled_accessibility_services {screen}; settings put secure accessibility_enabled 1"); time.sleep(5)
    state("初"); rebind(); state("入れ直し後"); sh(f"pm disable {screen}", check=False); time.sleep(12); sh(f"pm enable {screen}", check=False); time.sleep(12); state("部品を入れ直し後"); rebind(); state("両方の後")
    print("報告 記録", sh("logcat -d -b all | grep -E 'LineScreen|line_screen|AccessibilityServiceInfo|AccessibilitySecurity|package_changed' | tail -25 | cut -c1-300", check=False).replace(chr(10), chr(10) + "報告 "))
    sh(f"{fake} --es note とどいた知らせ"); sh("cmd notification post -t よその知らせ x 秘密の中身"); time.sleep(4); sh("input keyevent HOME"); time.sleep(2)
    sh(fake); time.sleep(6)  # KuriLine を通らずに開いた場合
    back_home(pkg); tap("^🧪"); wait("たまった記録: 1 件（通知 1、画面 0）"); assert sum("動いています" in n["text"] for n in nodes()) == 2; tap("^戻る$"); ok("LINE の通知だけを記録する。KuriLine から開いていなければ、画面は読まない")
    tap("^💚 LINEを開く$"); time.sleep(2); state("前")
    # uiautomator が外したサービスを、Android がつなぎ直さないことがある（試験だけの事情）
    sh("settings put secure enabled_accessibility_services ''"); time.sleep(1); sh(f"settings put secure enabled_accessibility_services {screen}; settings put secure accessibility_enabled 1"); time.sleep(3)
    state("後"); time.sleep(8); sh("input keyevent HOME"); time.sleep(16); sh(fake); time.sleep(5); back_home(pkg); tap("^🧪");
    wait("たまった記録: 5 件（通知 1、画面 4）"); wait("架空 花子: 5 件のうち、原文と一致 3"); wait("自分と相手が逆 0、日付違い 0、途中で切れ 0、原文にない 2"); shot("32-auto-score"); ok("画面から自分と相手を読み分け、原文と比べて数える")
    tap("^記録を見る"); t = " ".join(n["text"] for n in nodes()); assert "自分: おはよう 三角鉛筆の話" in t and "2026-12-01 10:00" in t and "とどいた知らせ" in t and "打ちかけ" not in t and "秘密の中身" not in t, t; tap("^閉じる$"); ok("打ちかけの文字と、LINE 以外の通知は記録しない")
    tap("^画面の作りの報告"); t = " ".join(n["text"] for n in nodes()); assert "時刻" in t and not any(x in t for x in ("三角鉛筆", "花子", "なおした", "とどいた")), t; shot("33-report"); tap("^閉じる$"); ok("報告に会話の文字が入らない")
    tap("^記録を全部消す$"); tap("^消す$"); wait("たまった記録: 0 件"); tap("^B. 開いたトーク"); tap("^A. 届いた通知"); time.sleep(1); assert sum(n["text"].startswith("オフ") for n in nodes()) == 2; tap("^戻る$")
    assert "とどいた" not in "".join(hub.files().values()); sh("pm uninstall jp.naver.line.android"); sh("settings put secure enabled_accessibility_services ''"); ok("消去と停止。GitHub には何も送っていない")


def run(pkg, hub, d):
    put(d, "talk1.txt", HEAD + DAY1 + DAY2); put(d, "talk2.txt", HEAD + NEXT); put(d, "other.txt", "ただの文章です")
    back_home(pkg)
    pick("other.txt"); wait("取り込めませんでした"); tap("^閉じる$"); ok("トーク履歴でないファイルを断る")
    put(d, "group.txt", "[LINE] 架空の会のトーク履歴\n保存日時：2026/12/30 01:00\n\n2026/12/28(月)\n10:00\t甲\tこんにちは\n10:01\t乙\tどうも\n10:02\t丙\tはい\n")
    pick("group.txt"); wait("あなたの発言は"); shot("22-self"); tap("この中に自分はいない"); tap("^決定$"); wait("追加: 3 件"); tap("履歴を見る"); wait("^3 件$"); tap("^⋮$"); tap("この相手を消す"); tap("^消す$"); wait("^0 件$"); tap("^‹$"); ok("自分が分からないグループでは尋ねる")
    pick("talk1.txt"); wait("自分: 栗山"); wait("相手: 架空 花子"); shot("22-auto")
    wait("追加: 6 件"); tap("^閉じる$"); wait("最後の取り込み.*追加 6 件"); ok("ファイルからの取り込み。同じ分の同じ発言も2件とも残る")
    share("talk1.txt"); wait("追加: 0 件"); wait("すでにあったもの: 6 件"); shot("23-again"); tap("^閉じる$"); ok("ほかのアプリからの共有。同じ履歴の追加はゼロ、質問もゼロ")
    share("talk2.txt"); wait("追加: 3 件"); wait("確認待ち: 1 件"); wait("今回の履歴にないもの: 1 件"); tap("履歴を見る"); ok("差分だけを追加し、編集らしいものは保留、短い履歴でも記録を消さない")
    wait("^9 件$"); wait("相手: 架空 花子"); shot("24-history")
    tap("確認待ち 1 件"); tap("なおした"); tap("別の発言として足す"); wait("^0 件$"); tap("確認待ちを閉じる"); wait("^10 件$"); ok("確認待ちを本人が決める")
    tap("^発言者:"); tap("^自分$"); wait("^4 件$"); tap("^⋮$"); tap("どれが自分かを"); tap("^架空 花子$"); wait("^5 件$"); tap("^⋮$"); tap("どれが自分かを"); tap("^栗山$"); wait("^4 件$"); tap("^発言者:"); tap("^全員$"); wait("^10 件$"); ok("自分を選び直せる")
    tap("^発言者:"); tap("^自分$"); wait("^4 件$"); tap("^発言者:"); tap("^架空 花子$"); wait("^5 件$"); tap("^発言者:"); tap("^全員$"); ok("人物別の検索")
    tap("言葉で探す", cls="EditText"); sh("input text 50%"); sh("input keyevent ENTER"); time.sleep(1); wait("^1 件$"); wait("50%引き_セール"); shot("25-search"); ok("言葉で検索（% を文字として扱う）")
    tap("50%", cls="EditText"); sh("input keyevent MOVE_END; input keyevent DEL DEL DEL"); sh("input keyevent ENTER"); wait("^10 件$")
    tap("^新しい順$"); wait("ひみつの相談"); tap("^古い順$"); tap("ひみつ|おはよう 三角鉛筆"); tap("この発言は同期しない"); time.sleep(1); wait("同期しない"); tap("^‹$"); ok("時系列の並べ替えと、発言ごとの除外")

    back_home(pkg); tap("GitHubへ同期"); wait("同期の鍵を登録"); tap("github_pat_", cls="EditText"); sh("input text ghp_old"); tap("^登録する$"); wait("登録できません"); tap("^閉じる$")
    hub.wide = True; tap("^github_pat_…", cls="EditText"); sh("input text " + hub.KEY); tap("^登録する$"); wait("ほかの非公開リポジトリにも届きます"); tap("^閉じる$")
    hub.wide = False; hub.private = False; tap("^登録する$"); wait("非公開であることを確かめられません"); tap("^閉じる$"); hub.private = True; tap("^登録する$"); wait("鍵を登録しました"); tap("^閉じる$"); ok("旧式の鍵、広すぎる鍵、公開リポジトリを断る")
    assert hub.head == "first"; ok("鍵を登録しただけでは、何も送らない")
    tap("GitHubへ同期"); n = wait("架空 花子"); assert n["checked"], "最初から選ばれていない"; wait("自分 3 件、相手など 6 件"); shot("27-preview"); tap("中身を見る"); wait("送る中身"); tap("^戻る$"); wait("架空 花子"); assert hub.head == "first"
    tap("^やめる$"); assert hub.head == "first"; ok("全員が最初から選ばれ、「送る」までは送らない")
    hub.private = False; tap("GitHubへ同期"); tap("^送る$"); wait("何も送っていません"); tap("^閉じる$"); assert hub.head == "first"; hub.private = True; ok("公開になっていたら止まる")
    sync("同期しました"); tap("^閉じる$")
    data = lambda: {k: v for k, v in hub.files().items() if k != "README.md"}
    rows = [json.loads(x) for k, v in data().items() if k.endswith(".jsonl") for x in v.splitlines()]; body = "".join(data().values())
    assert len(rows) == 9 and sum(r["is_self"] for r in rows) == 3 and all(r["is_self"] == (r["by"] == "self") for r in rows), rows; assert "架空 花子" in body and "三角鉛筆" not in body, body; ok("双方の発言を送り、本人の発言を区別できる。除外した1件は送らない")
    head = hub.head; sync("すでに最新"); tap("^閉じる$"); assert hub.head == head; ok("変更がなければ、何も書かない")
    k = next(k for k in hub.files() if k.endswith("2026-12.jsonl")); hub.set({**hub.files(), k: "AI が直した\n", "interpretations/x.md": "解釈"})
    put(d, "talk3.txt", HEAD + NEXT + "10:04\t架空 花子\t通話時間 0:07\n"); share("talk3.txt"); wait("追加: 1 件"); tap("^閉じる$"); back_home(pkg)
    sync("一部を保留しました"); shot("28-conflict"); tap("^閉じる$"); assert hub.files()[k] == "AI が直した\n" and hub.files()["interpretations/x.md"] == "解釈"; ok("ほかの変更を上書きしない。AI の解釈に触れない")
    hub.set({**hub.files(), k: hub.commits[head]["KuriLine-Data/" + k]}); sync("同期しました"); tap("^閉じる$"); assert '"kind":"call","text":"通話時間 0:07"' in hub.files()[k]; ok("元に戻れば、増えた分だけ送る。通話は通話として記録する")
    tap("GitHubへ同期"); tap("架空 花子"); tap("^送る$"); wait("送信済みの分は"); tap("GitHub からも消す"); wait("同期しました", secs=90); tap("^閉じる$")
    assert not [x for x in hub.files() if x.startswith("conversations/")] and "interpretations/x.md" in hub.files() and json.loads(hub.files()["index.json"])["conversations"] == []; ok("外した人を GitHub から消しても、AI の解釈は残る")
    tap("GitHubへ同期"); assert not wait("架空 花子")["checked"]; tap("^やめる$"); ok("外した人は、次も外れたまま")
    tap("^📚 トーク履歴"); wait("^11 件$"); tap("^相手: "); tap("^架空 花子$"); tap("^⋮$"); tap("この相手を消す"); tap("^消す$"); wait("^0 件$"); tap("^‹$"); ok("端末の会話を、相手ごとに消せる")
    auto_flow(pkg, d, hub)
    assert hub.outside() == hub.OUT; ok("KuriLine-Data の外のファイルは、何も変わらない")
    log = sh("logcat -d"); assert "ひみつの相談" not in log and hub.KEY not in log and "三角鉛筆" not in log; ok("端末のログに、本文と鍵が出ない")
    shot("29-home")
