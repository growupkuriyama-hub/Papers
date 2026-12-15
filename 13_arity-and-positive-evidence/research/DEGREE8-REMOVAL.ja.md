# 論文13 次数8（対角の評価）の削除（2026-12-15）

著者の判断により、一穴・対角での次数8（命題「The diagonal estimate」、標本費用 $O_s(|G|^5T_G^3)$、代表長 $O_s(N^4\tau^3)$）を現行原稿から外した。研究成果の撤回ではなく、査読範囲を分類に集中させるための整理である。

## 原本の保全

- 基準 main: `403e274e`（B+ 版、系2.9 移動・AI 申告修正後、PDF 更新済み）。
- 退避先: [archive/pre-no-degree8-403e274/](archive/pre-no-degree8-403e274/)。英日の全 TeX・PDF・README・PAPER.yaml・AUDIT・checks/replay.txt を複製した。
- [基準コミットの原本](https://github.com/growupkuriyama-hub/Papers/tree/403e274e/13_arity-and-positive-evidence)。
- それ以前の完全版（局所群の精密評価などを含む）は [archive/pre-bplus-d0a3033/](archive/pre-bplus-d0a3033/) にある。

## 変更内容（英日とも）

| 箇所 | 変更 |
|---|---|
| 要旨 | 「一穴の標本費用は次数8」の文を削除。独立検査に一様な次数がないことは維持（「by contrast」を外す） |
| 導入 主結果D | 「Explicit degrees」を「Degrees」に。次数8の記述を削除し、像の大きさの種類数に応じた次数の増加とその必要性を述べる |
| 定理2.6 の後の注 | 「$\bar d=f=1$ で次数8」の一文を削除 |
| 2.5節 | 「Few sites を二か所で使う」を「一度だけ証明する」に |
| 7節（学習） | 付録による次数8への精密化の文を削除。未定義になる $\Gamma$ を $\mathrm{poly}(|G|,T_G)$ に置換 |
| 5節 | Few sites の後の「命題 degree でも使う」、節末の対角次数の段落を削除 |
| 付録A | 見出しを「Degrees」に。「The degree on the diagonal」（命題・表4）と「Original CFG parameters」を削除。多穴の次数、一穴独立検査の次数と系「No uniform degree for independent tests」は維持 |

主分類の証明（§3–7）の数学的経路は変更していない。Few sites の主張は局所周期で使う形のまま。

## 検証

英日とも latexmk で通常ビルド成功、未定義参照・引用なし。31 ページ（英）。`checks/replay.py` の構造検査はラベル 76→74、独立行数式 57→55 に更新。計測（metrics.py）：総語数 17,466→16,636、主張 37→36、証明語数 6,329→5,847。Lean 再検証は未実施（既存の対応表は基準 423ea732）。

## 復元手順（安全な別ブランチ）

```sh
git switch -c 13/restore-degree8
d=13_arity-and-positive-evidence
git restore --source=403e274e -- "$d/main.tex" "$d/classification.tex" "$d/learning.tex" "$d/period.tex" "$d/degree.tex" "$d/japanese/main_JP.tex" "$d/japanese/classification.tex" "$d/japanese/learning.tex" "$d/japanese/period.tex" "$d/japanese/degree.tex" "$d/checks/replay.txt"
git diff
git add -- "$d" && git commit -m "Restore diagonal degree 8 in a separate branch"
```

削除後に他の箇所を編集していれば、上の5ファイル（英日）について差分を確認して手で統合する。main を強制的に巻き戻さない。

## 追加：付録の解消（2026-12-16）

次数8に続き、著者の判断で系「No uniform degree for independent tests」（cor:radix）も外し、付録をなくした。

- 基準 main: `bff9ccdd`。退避先: [archive/pre-no-radix-bff9ccd/](archive/pre-no-radix-bff9ccd/)（英日の全 TeX・PDF・README・PAPER.yaml・AUDIT・checks/replay.txt）。
- 要旨：独立検査に一様な次数がないとする最後の一文を削除。
- 導入：主結果 D（Degrees）と「付録は分類に使わない」の文を削除。節の案内、表2の注記、2.5節の付録への言及を削除。
- 付録の残り二段落は本文の注に吸収：多穴の次数 $f k_\theta$ は §4「Conclusion for $\bar d\ge2$」の直後の段落「The degree」へ、一穴の次数が像の大きさの種類数 $\ell_s$ に高々線形であることは §5「Completion for $\bar d=1$」の証明末尾の一文へ。
- `degree.tex`（英日）を現行ソースから削除（退避先と Git 履歴に残る）。
- 検証：英日 latexmk 成功、未定義参照・引用なし。英 30 ページ。replay の構造検査はラベル 74→72。総語数 16,636→16,165、主張 36→35、証明語数 5,847→5,628。

復元（別ブランチで）：

```sh
git switch -c 13/restore-radix
d=13_arity-and-positive-evidence
git restore --source=bff9ccdd -- "$d/main.tex" "$d/classification.tex" "$d/completion.tex" "$d/period.tex" "$d/degree.tex" "$d/japanese/main_JP.tex" "$d/japanese/classification.tex" "$d/japanese/completion.tex" "$d/japanese/period.tex" "$d/japanese/degree.tex" "$d/checks/replay.txt"
git diff
```

次数8まで戻す場合は前節の手順（基準 `403e274e`）を使う。
