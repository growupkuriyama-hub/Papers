"""履歴の取り込み → 重複なし → 差分 → 検索 → 非公開リポジトリへの同期。会話はすべて架空"""
import json, time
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


def scope(label, agree=True, real=False):
    tap("同期対象管理"); tap("架空 花子"); tap("GitHub へ送る範囲"); tap(label)
    ok_ = wait("^決定$")
    if agree: assert not ok_["on"], "配慮の確認なしで決定できてしまう"; tap("塾の生徒さん")
    if real: tap("相手の名前を実名で送る")
    tap("^決定$")


def hide_keyboard():
    for _ in range(4):
        if "mInputShown=true" not in sh("dumpsys input_method", check=False): return
        sh("input keyevent ESCAPE"); time.sleep(1)


def sync(expect):
    tap("GitHubへ同期"); tap("^送る$", secs=90); wait(expect, secs=90)


def run(pkg, hub, d):
    put(d, "talk1.txt", HEAD + DAY1 + DAY2); put(d, "talk2.txt", HEAD + NEXT); put(d, "other.txt", "ただの文章です")
    back_home(pkg)
    pick("other.txt"); wait("取り込めませんでした"); tap("^閉じる$"); ok("トーク履歴でないファイルを断る")
    pick("talk1.txt"); wait("どのトークに入れますか"); tap("新しいトークとして登録"); wait("生徒さんや保護者"); tap("^登録$"); wait("あなたの発言は"); shot("22-self"); tap("^栗山$"); tap("^決定$")
    wait("追加: 6 件"); tap("^閉じる$"); wait("最後の取り込み.*追加 6 件"); ok("ファイルからの取り込み。同じ分の同じ発言も2件とも残る")
    share("talk1.txt"); wait("追加: 0 件"); wait("すでにあったもの: 6 件"); shot("23-again"); tap("^閉じる$"); ok("ほかのアプリからの共有。同じ履歴の追加はゼロ、質問もゼロ")
    share("talk2.txt"); wait("追加: 3 件"); wait("確認待ち: 1 件"); wait("今回の履歴にないもの: 1 件"); tap("履歴を見る"); ok("差分だけを追加し、編集らしいものは保留、短い履歴でも記録を消さない")
    wait("^9 件$"); wait("相手: 架空 花子"); shot("24-history")
    tap("確認待ち 1 件"); tap("なおした"); tap("別の発言として足す"); wait("^0 件$"); tap("確認待ちを閉じる"); wait("^10 件$"); ok("確認待ちを本人が決める")
    tap("^発言者:"); tap("^自分$"); wait("^4 件$"); tap("^発言者:"); tap("^架空 花子$"); wait("^5 件$"); tap("^発言者:"); tap("^全員$"); ok("人物別の検索")
    tap("言葉で探す", cls="EditText"); sh("input text 50%"); sh("input keyevent ENTER"); time.sleep(1); wait("^1 件$"); wait("50%引き_セール"); shot("25-search"); ok("言葉で検索（% を文字として扱う）")
    tap("50%", cls="EditText"); sh("input keyevent MOVE_END; input keyevent DEL DEL DEL"); sh("input keyevent ENTER"); wait("^10 件$"); hide_keyboard()
    tap("^新しい順$"); wait("ひみつの相談"); tap("^古い順$"); tap("ひみつ|おはよう 三角鉛筆"); tap("この発言は同期しない"); time.sleep(1); wait("同期しない"); tap("^‹$"); ok("時系列の並べ替えと、発言ごとの除外")

    back_home(pkg); tap("GitHubへ同期"); wait("同期の鍵を登録"); tap("github_pat_", cls="EditText"); sh("input text ghp_old"); tap("^登録する$"); wait("登録できません"); tap("^閉じる$")
    hub.wide = True; tap("^github_pat_…", cls="EditText"); sh("input text " + hub.KEY); tap("^登録する$"); wait("Research-Library にも届きます"); tap("^閉じる$")
    hub.wide = False; hub.private = False; tap("^登録する$"); wait("非公開であることを確かめられません"); tap("^閉じる$"); hub.private = True; tap("^登録する$"); wait("鍵を登録しました"); tap("^閉じる$"); ok("旧式の鍵、広すぎる鍵、公開リポジトリを断る")
    tap("GitHubへ同期"); wait("送るものがありません"); tap("^閉じる$"); assert hub.head is None; ok("既定では何も送らない")

    scope("自分の発言だけを送る"); wait("自分の発言だけを送る"); shot("26-scope"); tap("^閉じる$"); tap("GitHubへ同期"); wait("この内容を GitHub に送ります"); shot("27-preview"); tap("^送る$"); wait("同期しました"); tap("^閉じる$")
    f = hub.files(); body = "".join(v for k, v in f.items() if k != "README.md"); assert "三角鉛筆" not in body
    assert "花子" not in body and "ひみつ" not in body and "二行" not in body and "はい" in body, body
    rows = [json.loads(x) for k, v in f.items() if k.endswith(".jsonl") for x in v.splitlines()]; assert rows and all(r["is_self"] and r["by"] == "self" for r in rows); ok(f"自分の発言だけを送る。相手の言葉も名前も出ない（{len(rows)} 件）")
    hub.private = False; before = hub.head; tap("GitHubへ同期"); tap("^送る$"); wait("何も送っていません"); tap("^閉じる$"); assert hub.head == before; hub.private = True; ok("途中で公開に変わったら止まる")

    scope("相手の発言も送る"); tap("^閉じる$"); sync("同期しました"); tap("^閉じる$")
    body = "".join(v for k, v in hub.files().items() if k != "README.md"); assert "なおした" in body and "相手1" in body and "花子" not in body, body
    n = len([1 for k, v in hub.files().items() if k.endswith(".jsonl") for _ in v.splitlines()]); assert n == 9, n; ok("双方の発言を仮名で送る。除外した1件は送らない")
    head = hub.head; sync("すでに最新"); tap("^閉じる$"); assert hub.head == head; ok("変更がなければ、何も書かない")

    k = next(k for k in hub.files() if k.endswith("2026-12.jsonl")); hub.set({**hub.files(), k: "AI が直した\n", "interpretations/x.md": "解釈"})
    scope("相手の発言も送る", real=True); tap("^閉じる$"); sync("一部を保留しました"); shot("28-conflict"); tap("^閉じる$"); assert hub.files()[k] == "AI が直した\n" and hub.files()["interpretations/x.md"] == "解釈"; assert "架空 花子" in "".join(hub.files().values()); ok("ほかの変更を上書きしない。AI の解釈に触れない")
    hub.set({**hub.files(), k: hub.commits[head][k]})  # 元に戻す
    tap("同期対象管理"); tap("架空 花子"); tap("GitHub へ送る範囲"); tap("端末のみ"); tap("^決定$"); wait("これからは送りません"); tap("次の同期で消す"); tap("^閉じる$"); sync("同期しました"); tap("^閉じる$")
    assert not [x for x in hub.files() if x.startswith("conversations/")] and "interpretations/x.md" in hub.files() and json.loads(hub.files()["index.json"])["conversations"] == []; ok("GitHub から消しても、AI の解釈と端末の記録は残る")
    tap("^📚 トーク履歴"); wait("^10 件$"); tap("^‹$")
    log = sh("logcat -d"); assert "ひみつの相談" not in log and hub.KEY not in log and "三角鉛筆" not in log; ok("端末のログに、本文と鍵が出ない")
    shot("29-home")
