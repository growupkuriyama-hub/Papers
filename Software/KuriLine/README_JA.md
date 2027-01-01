# KuriLine for Android

栗山さん専用の Android アプリです。「KuriTexWork」タブで KuriTexWork モバイル版を使い、「KuriLine」タブですぐ LINE を開き、「KuriLine設定」タブで LINE の会話を取り込み、探し、選んだ分だけを非公開の GitHub に同期します。

| 読みたいこと | 文書 |
|---|---|
| 最初のインストールと実機の確認 | `docs/FIRST_INSTALL_JA.md` |
| 署名鍵の保管・復旧・引き継ぎ | `docs/SIGNING_JA.md` |
| 仕様と、変えてはいけないもの | `docs/SPEC_JA.md` |
| Me同期とのつなぎ方（案） | `docs/ME_SYNC_JA.md` |

## スマホでの更新（栗山さん）

「GrowUp🌱 バージョン更新」→「ダウンロードして更新」→ Android の「更新」→ アプリをもう一度開く。PC は使いません。

作品 PDF の取り直し（作品を開いて「ファイル更新✨」）と、会話の「GitHubへ同期」は、別の操作です。

## LINE の会話（栗山さん）

1. LINE のトークで「≡」→「設定」→「トーク履歴を送信」→ **KuriLine** を選ぶ
2. 相手と自分は自動で見分ける。分からないときだけ尋ねる
3. 「📚 トーク履歴」で、相手・発言者・期間・言葉から探す
4. 「☁️ GitHubへ同期」を押し、名前の一覧を確かめて「送る」を押す。送りたくない人はチェックを外す

取り込んだ人は、全員が最初から選ばれています。「送る」を押すまでは、何も送りません。同期先は、非公開の `Research-Library/KuriLine-Data/`。`Research-Library` だけに書ける鍵が必要です（「⚙️ 設定」→「同期の鍵を登録」）。

## 次の版の出し方（ChatGPT・Claude・開発者）

署名鍵は要りません。鍵を尋ねたり、作り直したりしないでください。

1. `kuriline/` で始まるブランチで直す
2. `releases/<次の版>.json` を足す。`versionCode` は必ず前より大きくする。`notes` は更新画面にそのまま出るので、日本語で短く書く。配布済みの版の JSON は変えない。`source` が付いた版は、そのコミットのソースから作られる
3. push すると「KuriLine の試験」が動く。エミュレータで、更新・取り消し・別署名・破損などを通す
4. 合格したら `main` に入れる。「KuriLine の配布」が、ビルド → 署名 → GitHub Releases → 本物の配布先からの更新確認まで行う
5. 最後の「本物の配布先から更新できるかを確かめる」まで緑になったことを見てから、栗山さんに知らせる

不具合のある版を出したときは、番号を戻さず、直した次の版を出します。

**頼み方の例**

> growupkuriyama-hub/Papers の Software/KuriLine を改良してください。内容は「○○」。README_JA.md と docs/SPEC_JA.md に従い、次の版を配布するところまで進めてください。

KuriTexWork の画面（`../KuriTexWork/android`）を直して main に入れると、`kuriline-follow.yml` が KuriLine の全試験を通し、次の版（番号の最後を1つ上げる）を自動で配布する。試験に落ちたら配布せず、毎朝やり直す。`../KuriTexWork/config/contents.json` に作品を足すだけなら、KuriLine の版上げは不要で、「全刷新」で届く。

共有など端末の機能を新しく使うときは、WebView にない機能を `embed-share.js` と `ShareOut.kt` のように KuriLine 側へ足す必要がある。

## 手元でのビルド

Node.js 22、JDK 17、Android SDK 35 が必要です。

```
tools/build_web.sh
./gradlew :app:testTrialReleaseUnitTest :app:assembleTrialRelease
```

## 試験用と本番用

| | 本番用 | 試験用 |
|---|---|---|
| 名前とアイコン | KuriLine（青） | KuriLine 試験（赤） |
| パッケージ名 | `io.github.growupkuriyama.kuriline` | 末尾に `.trial` |
| 署名 | 本番の鍵（Secrets） | 試験のたびに作って捨てる鍵 |
| 更新元 | GitHub Releases | エミュレータの模擬配布先だけ |
| 配布 | `kuriline-v*` の Releases | しない |
