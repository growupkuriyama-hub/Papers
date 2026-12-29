# Papers 特別編 ｜ 文法微分

栗山 貴之『有限モノイド文脈自由文法編集プロファイルの正規逆ファイバー』

[PDF（17ページ）](main.pdf) · [XeLaTeX 原稿](main.tex)

生成規則を一つ追加したとき、指定した変化をもたらす右辺をすべて集めると、どのような言語になるかを調べる。

## 組版

main.tex だけを保存し、同じディレクトリで次を実行する。

```sh
xelatex main.tex
xelatex main.tex
```

UTF-8。標準の article、fontspec と AMS 数式・定理パッケージを使用。日本語フォントは Noto Serif CJK JP、原ノ味明朝、Yu Mincho の順に選択する。参考文献は本文に収録済み。専用クラスや BibTeX は不要。
