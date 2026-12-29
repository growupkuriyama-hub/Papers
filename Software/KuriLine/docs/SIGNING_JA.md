# 署名鍵の保管・復旧・引き継ぎ

Android は「前の版と同じ鍵で署名された APK」だけを上書き更新として受け付けます。鍵を両方の控えごと失うと、アプリを消して入れ直すしかなくなり、端末内のデータも失われます。

## 仕組み

| 何を | どこに | 見られる人 |
|---|---|---|
| 鍵のファイル `KuriLine-signing-key.p12`（控え） | 栗山さんの非公開の場所（Google ドライブなど） | 本人だけ |
| そのパスワード（控え） | 鍵とは別の場所（Google パスワード マネージャーなど） | 本人だけ |
| 同じ2つ（作業用） | Papers の GitHub Actions Secrets | 登録後は誰も読めない。配布のワークフローだけが使う |
| 鍵の指紋（公開情報） | 配布した APK、`docs/signing-cert-sha256.txt` | 誰でも |

- 鍵は `tools/keymaker/KuriLine-key.html` を開いたブラウザーの中で作る。このページは通信を禁止してあり、鍵は Claude・ChatGPT・GitHub のコードのどこにも渡らない
- **Claude も ChatGPT も鍵を必要としない。** 開発を引き継ぐ側は、ソースと `releases/<版>.json` を `main` に入れるだけ。署名は GitHub が行う
- 配布の前に、直前の正式版と同じ鍵かを自動で確かめる。違えば何も配布せずに止まる

## 最初の1回だけ行うこと（栗山さん）

PC の Chrome がいちばん確実です。

1. `KuriLine-key.html` を開き、「新しい鍵を作る」を押す
2. 「鍵のファイルを保存」を押し、`KuriLine-signing-key.p12` を非公開の場所に置く
3. 「パスワードをコピー」を押し、パスワード マネージャーに「KuriLine 署名鍵」として保存する
4. https://github.com/growupkuriyama-hub/Papers/settings/secrets/actions/new を開き、ページの案内どおり2つの Secret を登録する
   - `KURILINE_KEYSTORE_BASE64`
   - `KURILINE_KEYSTORE_PASSWORD`
5. https://github.com/growupkuriyama-hub/Papers/actions/workflows/kuriline-release.yml を開き、「Run workflow」を押す（Claude や ChatGPT に頼んでもよい）

会話、メール、メモ、コードには貼らないでください。

## 復旧

- **GitHub の Secret が消えた・リポジトリを移した**: 同じページの「控えを読み込む」に、鍵のファイルとパスワードを入れて、もう一度登録する。**新しい鍵を作らない**
- **控えの片方を失った**: すぐに作り直さない。Secret が残っていれば更新は続けられる。Claude か ChatGPT に相談する
- **鍵が漏れた疑いがある**: Secret を消し、配布を止める。鍵の交換（APK Signature Scheme v3 の rotation）を検討する

## 残っている危険

- Papers に**書き込める人**は、ワークフローを書き換えて Secret を使えます。書き込み権限を他の人に渡さず、GitHub の2段階認証を有効にしてください。これは Claude や ChatGPT に渡した GitHub の権限も同じです
- 鍵の指紋が違う版は、配布されたとしてもアプリと Android の両方が拒否します
