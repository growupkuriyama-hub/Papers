# 退避：独立な正則検査による分類（2026-12-24）

論文13を「代入の型付け \(s\) だけ」に絞った改稿で削った内容の写し。改稿直前の main（4298f3ba）の英日両版の TeX と `checks/` をそのまま置いてあり、この場所で単独にビルドできる。現行原稿の一部ではない。

## 削った内容と場所（番号は退避版）

| 内容 | ファイル | ラベル |
| --- | --- | --- |
| 序論 §1.3「正例に課す正則制約」の一般の検査、要旨の最後の段落 | classification.tex, main.tex | `sec:intro-tests` |
| 第二の型付け t、検査族 C、露出した冪等元、イデアル I、条件 F_C | classification.tex §2.5 | `def:tests`, `eq:exposed`, `eq:FC` |
| 定理 2.12 の一般形（独立な観測） | classification.tex | `th:completion` |
| 検査を制限した場合の補題、検査の向きの例 | growth.tex §4.1 | `lem:restricted`, `ex:direction` |
| 検査の向きを使う空所の分解 | period.tex §6.5 | `lem:decomp` |
| 外側の語 p̄, q̄ を付けた符号化（s と無関係な検査での下界） | obstruction.tex §7.2 | `lem:boundary`, `lem:encoded` |
| 三つのブロックの定理と DFA での O(\|Σ\|n²) 判定 | obstruction.tex §7.6 | `th:pair`, `cor:intrinsic` |

## 別論文にするときの問い

代入の型付けと無関係な固定正則言語 R について、L(G) ∩ R が空でないとき、その最短語は |G| と規則の厚みの多項式で抑えられるか。一穴では R だけで決まり、R の DFA から二乗時間で判定できる。二穴以上では常に抑えられる。

Lean の対応は `formalization/COVERAGE_DEC19.md`（`th:completion`、`th:pair`）と `formalization/P13/ThreeBlockDFA.lean` にある。
