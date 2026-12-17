# 論文13 範囲の整理（改訂計画の項目8・9、2026-12-17）

改訂計画（Project `claude/paper13_revision_plan_2026-12-17.md`）の項目8・9。方針は「下界はいちばん弱い対象（CFG・ランク2）、上界はいちばん広い対象（MCFG）で示し、文法に触れない主張は語・言語の主張として書く」。主定理の経路に入らない MCFG 部分と数値を外す。研究成果の撤回ではない。

## 原本の保全

- 基準 main: `83a7bd78`（項目2〜7を反映した版、PR #818）。
- 退避先: [archive/pre-scope-trim-83a7bd78/](archive/pre-scope-trim-83a7bd78/)（英日の TeX と `checks/replay.txt`。PDF は基準コミットからビルドできる）。
- 退避先の旧原稿を現在の TeX の入力にしない。

## 採否表

| 対象 | 処置 | 旧番号 → 新番号 | 理由 |
|---|---|---|---|
| 系「Reduced samples at a fixed cap」(`cor:cap`) | 削除 | 系7.9 → なし | 固定ランクの $O(\lvert G\rvert)$ 個の標本と多項式時間は命題7.4 だけで出る。命題2.8(a) にも不要。表3 の行も削除 |
| 系「Regular tuple labels」(`cor:labels`) と小節「Regular labels on the sorts」 | 削除 | 系7.11 → なし | どこからも使われない |
| 例「A long typed yield with a short representative」 | 一文に縮約 | 例7.5 → なし | 主定理の経路に入らない |
| 補題「Moving powers」(`lem:move`) | 表示式 (M$_A$)（`eq:movepow`）に | 補題4.3 → 式 | (M) の特殊例で、証明は二行 |
| §4 末「The degree」、§5 末の次数の式 | 削除（§5 末は多項式性の一文に） | — | 分類に使わない数値 |
| §8「Comparison of languages」の系 (`th:boolean`) | 定理3.5 の直後の系に移し、証明を一段落に | 系8.1 → 系3.7 | 定理3.5 の使い道として残す。節を一つ減らす |

番号の変わったもの：例3.7 → 3.8、補題4.4・4.5 → 4.3・4.4、補題7.6・7.7 → 7.5・7.6、命題7.8 → 7.7、補題7.10 → 7.8、§7.7 → §7.6、§9（結論）→ §8。

項目9として、要旨・導入 §1.4–§1.5・定理2.6 の後の注の「fan-out ではなく穴の数」を、「$f=1$ でも二穴ならどの型付けでも多項式。一穴の困難族はランク2の CFG なので fan-out を増やしても残る」に揃え、$\Sub_2(s)$ の各言語が $L\cap B_s$ で決まることを一文で加えた。

## 復元手順（別ブランチで）

```sh
git switch -c 13/restore-pre-scope-trim
d=13_arity-and-positive-evidence
git restore --source=83a7bd789d4044a627a4d3b274900d4a392ef336 -- "$d/main.tex" "$d/classification.tex" "$d/growth.tex" "$d/completion.tex" "$d/period.tex" "$d/obstruction.tex" "$d/learning.tex" "$d/comparison.tex" "$d/references.tex" "$d/japanese" "$d/checks/replay.txt"
```

一部だけ戻す場合は、上の表のラベルを手がかりに退避先から該当箇所を移し、番号と `checks/replay.txt` を合わせる。現在の main を強制的に巻き戻さない。

## 検証

英日とも通常ビルドで未定義参照なし（英32頁、日31頁）。`checks/replay.py` はラベル 77→74、独立数式 61→59 に更新。他の6検査の出力は保存値と一致。Lean は再実行していない。削除した主張の Lean 証明（`fixed_cap_exact`、`regular_cell_operator` など）は形式化の資産として残り、対応表 [formalization/COVERAGE_STAGE9.md](../formalization/COVERAGE_STAGE9.md) では「原稿から削除」と記録した。
