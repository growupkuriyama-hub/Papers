# KuriLine for Android

栗山さん専用の Android アプリです。左タブで KuriTexWork モバイル版を使い、右タブで公式LINEの起動と、履歴の整理（開発中）を行います。

| 読みたいこと | 文書 |
|---|---|
| 最初のインストールと実機の確認 | `docs/FIRST_INSTALL_JA.md` |
| 署名鍵の保管・復旧・引き継ぎ | `docs/SIGNING_JA.md` |
| 仕様と、変えてはいけないもの | `docs/SPEC_JA.md` |

## スマホでの更新（栗山さん）

「GrowUp🌱 バージョン更新」→「ダウンロードして更新」→ Android の「更新」→ アプリをもう一度開く。PC は使いません。

作品 PDF の取り直し（作品を開いて「ファイル更新✨」）と、会話の「全同期」（未実装）は、別の操作です。

## 次の版の出し方（ChatGPT・Claude・開発者）

署名鍵は要りません。鍵を尋ねたり、作り直したりしないでください。

1. `kuriline/` で始まるブランチで直す
2. `releases/<次の版>.json` を足す。`versionCode` は必ず前より大きくする。`notes` は更新画面にそのまま出るので、日本語で短く書く。配布済みの版の JSON は変えない
3. push すると「KuriLine の試験」が動く。エミュレータで、更新・取り消し・別署名・破損などを通す
4. 合格したら `main` に入れる。「KuriLine の配布」が、ビルド → 署名 → GitHub Releases → 本物の配布先からの更新確認まで行う
5. 最後の「本物の配布先から更新できるかを確かめる」まで緑になったことを見てから、栗山さんに知らせる

不具合のある版を出したときは、番号を戻さず、直した次の版を出します。

**頼み方の例**

> growupkuriyama-hub/Papers の Software/KuriLine を改良してください。内容は「○○」。README_JA.md と docs/SPEC_JA.md に従い、次の版を配布するところまで進めてください。

KuriTexWork の画面（`../KuriTexWork/android`）を直したときも、KuriLine の次の版を出すと左タブに届きます。`../KuriTexWork/config/contents.json` に作品を足すだけなら、KuriLine の版上げは不要です。通信できるときに起動すると、一覧が新しくなります。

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
