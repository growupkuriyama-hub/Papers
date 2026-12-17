# 論文11 日本語版

**単純木文法における正例証拠の複雑性：局所群と固定シグネチャ**

- [日本語 PDF](main_JP.pdf)・[日本語 TeX](main_JP.tex)
- [底本の英語 TeX](../main.tex)・[英語 PDF（再ビルド前）](../main.pdf)
- 底本の英語 TeX の Git blob: `e6d72ffd7101a5fa3d323e68df02d155ad5bdefb`。英文・和文の参考文献を同期し、公開済みの #1 のみを自己引用として残した。保存済み PDF は再ビルドまで旧版。

要旨から結論まで全9節を翻訳し、全定理・補題等の主張と証明、例、注意、図1、表1、再現性の記載、AI利用の宣言を収録しています。参考文献は書誌情報を原綴りで掲載しました。節・定理等・図表・文献の番号は英語版と同じです。ページ番号は組版により異なります。著者確認前の作業稿で、投稿は行っていません。

## ビルドと対応検査

TeX Live（XeLaTeX、latexmk、fontspec）と Noto Serif CJK JP の Regular／Bold を用意し、このディレクトリで次を実行します。

```sh
latexmk -xelatex -interaction=nonstopmode -halt-on-error main_JP.tex
python3 check_alignment.py
```

対応検査は底本 TeX の一致、定理環境の順序、ラベル、引用キー、再現性リンク、数式ブロックの一致を確認します。数式ブロック20件のうち、2件は式中の説明文のみを翻訳しています。翻訳の意味の一致を自動検査だけで保証するものではありません。
