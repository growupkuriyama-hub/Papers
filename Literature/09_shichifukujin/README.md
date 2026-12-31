# 七福神美容外来

原題『あるべき容姿 ― 七福神美容外来 ―』。全5ページ。閲覧は main.pdf、原稿は original.pdf。

## KuriTexWork での編集

main.tex の末尾にある Markdown が台本です。各ページの「##」と行頭の英字 ID を残し、本文を直してください。「|」で次の縦列へ移ります（右から左）。例えば「- use 使う？」を書き換えて LuaLaTeX で再組版します。枠に合わせて文字が縮むので、長くなる場合は改列してください。

## 組版

このディレクトリで lualatex main.tex を実行します。原画は original.pdf をコマごとに切り出し、文字部分だけを白で覆って組み直します。題字・看板・効果音・小さな相づちなどは原画の一部です。layout.lua の sheets が切り出し範囲、D が文字位置とマスクです。shift["3.2"]={2,0} のように設定すると3ページ目の第2領域をセリフごと右に2bp動かせます。署名は MeSignature.tex と leonald.png を使用します。

同梱の Kuripage は Noto CJK 日本語版から作成したサブセットです（OFL.txt）。未収録字には原ノ味フォントを使います。サブセットを再生成する場合のみ Linux の fonts-noto-cjk と fontTools を用意し、python3 font.py を実行します。
