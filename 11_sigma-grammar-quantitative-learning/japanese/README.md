# 論文11 日本語版

**単純木文法における正例証拠の複雑性：局所群と固定シグネチャ**

- [日本語 PDF](main_JP.pdf)・[日本語 TeX](main_JP.tex)
- [底本の英語 TeX](../main.tex)・[英語 PDF](../main.pdf)
- 底本の英語 TeX の Git blob: `cef1c7661029a7dad7888335bdd06dbe8ee1cd53`。TCS 向けの著者確認稿。日英 PDF はこの底本に合わせて再生成した。

要旨から結論までの全9節と付録A・Bを翻訳し、全定理・補題等の主張と本文の証明、例、注意、符号化の図、役割の表、再現性の記載、AI利用の宣言を収録しています。参考文献は書誌情報を原綴りで掲載しました。節・定理等・図表・文献の番号は英語版と同じです。ページ番号は組版により異なります。著者確認前の作業稿で、投稿は行っていません。

## ビルドと対応検査

TeX Live（XeLaTeX、latexmk、fontspec）と Noto Serif CJK JP の Regular／Bold を用意し、このディレクトリで次を実行します。

```sh
latexmk -xelatex -interaction=nonstopmode -halt-on-error main_JP.tex
python3 check_alignment.py
```

対応検査は底本 TeX の一致、定理環境の順序、ラベル、引用キー、再現性リンク、数式ブロックの一致を確認します。式中の説明文の翻訳は正規化して比較します。翻訳の意味の一致を自動検査だけで保証するものではありません。
