# KuriTexWork v1.2.0 インストール説明書

## 必要なもの

| 必要なもの | 確認・導入方法 |
|---|---|
| Windows 10 / 11（64bit） | － |
| Google Chrome 128 以降 | 通常は自動更新されています |
| TeX Live または MiKTeX | お使いの TeXworks で組版できていれば、そのまま使えます。無い場合は https://www.tug.org/texlive/ |
| Git for Windows | https://gitforwindows.org/ から入れてください（設定はすべて既定のまま）。またはコマンドプロンプトで `winget install --id Git.Git -e` |

Git と TeX の場所は自動で探します。足りないものは、インストール時の画面に「×」と導入方法が表示されます。

## 手順

**1. ZIP を解凍する**
`KuriTexWork-v1.2.0.zip` を右クリック →「プロパティ」→ 下部に「セキュリティ: 許可する」があればチェックして OK。その後、右クリック →「すべて展開」。

**2. インストーラーを実行する**
`installer` フォルダーの `install.bat` をダブルクリック。管理者権限は不要です。
「WindowsによってPCが保護されました」と出た場合は「詳細情報」→「実行」を選んでください（個人用のため、有料の発行元署名を付けていません）。

**3. Chrome に拡張機能を読み込む**
1. Chrome のアドレス欄に `chrome://extensions` と入力
2. 右上の「デベロッパー モード」をオン
3. 左上の「パッケージ化されていない拡張機能を読み込む」を押し、次のフォルダーを選ぶ
   `C:\Users\（ユーザー名）\KuriTexWork\extension`
4. パズルの形のアイコンから KuriTexWork をピン留めすると、1クリックで開けます

**4. 「金澤文法」を開く（初回だけ GitHub 認証）**
KuriTexWork のアイコンを押すと「金澤文法」が開きます。初回は GitHub のサインイン画面が出るので、「Sign in with your browser」で許可してください。以後は不要です。

**5. ブックマークする**
`Ctrl+D` で登録すれば、次回から直接開けます。
`chrome-extension://apififlnmpgilpopjoefpaagagbgbplb/editor.html?id=kanazawa`

インストール後、解凍したフォルダーと ZIP は削除して構いません。

## v1.0 から v1.2.0 への更新（この一度だけ手動）

v1.0 をお使いの場合は、アンインストールせずに次の3つだけ行います。

1. `KuriTexWork-v1.2.0.zip` をすべて展開し、`installer\install.bat` を実行
2. `chrome://extensions` を開き、KuriTexWork の丸い矢印（再読み込み）を押す
3. ブックマークから開き直し、「更新」の右に「バージョン更新」ボタンがあれば完了

原稿・GitHub 未同期の変更・バックアップ・作品設定・表示位置・拡張機能の ID・ブックマークは、すべてそのまま残ります。
以後は「バージョン更新」ボタンを押すだけです。

## アンインストール

`C:\Users\（ユーザー名）\KuriTexWork\uninstall.bat` を実行し、`chrome://extensions` で KuriTexWork を「削除」します。
原稿・設定・バックアップは残ります。不要なら、中身を確かめてから `KuriTexWork` フォルダーを手で削除してください。

## 困ったとき

| 表示・症状 | 対処 |
|---|---|
| 補助プログラムが見つかりません | `install.bat` を実行し、Chrome を完全に終了して開き直す |
| 補助プログラムがウイルス対策ソフトに止められた | `C:\Users\（ユーザー名）\KuriTexWork\app` を除外に登録する。`src` から自分でビルドすることもできます |
| TeX が見つかりません | `config\contents.json` の `tools.texBin` に `pdflatex.exe` のあるフォルダーを書く（例 `"D:/texlive/2026/bin/windows"`） |
| GitHub の認証に失敗する | もう一度「更新」を押す。別アカウントで入った場合は、Windows の「資格情報マネージャー」→「Windows 資格情報」で `git:https://github.com` を削除してやり直す |
| `c70ipxm.fd` が無いというエラー | TeX Live: 管理者のコマンドプロンプトで `tlmgr install cjk ipaex-type1` |

「ヘルプ → 動作環境の確認」で、検出された TeX・Git の一覧を見られます。
