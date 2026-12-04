# 08 — 実験プロトコル（Round 2）

環境: Python 3（標準ライブラリのみ）。乱数を使うのは `r2_dryer_models.py` のブートストラップだけ（seed 20261204）。出力は `code/out/`。各実験の定義は実行前に固定した。事後追加の実験はその旨を記す。

| ID | スクリプト | 目的 | 固定した定義 | 範囲 | 種別 |
|---|---|---|---|---|---|
| R2-A1 | `r2_a1_cost.py 8 10` | c(π) の 3 独立実装の一致（区間 DP / 分解木公式 / 全括弧付け総当たり） | 03 §1 | 全順列 n ≤ 8（総当たり n ≤ 7）、分離順列 n ≤ 10 | 事前（ChatGPT 案の公式の検証） |
| R2-B | `r2_processors.py 7` | 処理器 M0, M1, M2a, M2a_len, M2b, M2c の offline 最小費用と c の比較 | 05 §1（実行前に固定） | 全順列 n ≤ 7（Sep 外を含む） | 事前 |
| R2-B' | `r2_processors_contig.py` | M2d, M2e（入力隣接ブロック条件） | 05 §1 | 全順列 n ≤ 7 | **事後追加**（R2-B の結果を見て追加、定義は実行前に固定） |
| R2-B'' | `r2_production_stack.py` | 産出側スタックの生成可能集合 | 05 §6 | n ≤ 7 | 事後追加（05 の記述の検証） |
| R2-N1 | `r2_n1_trees.py 4 4` | Σ_m の CORE/ALL/HARM 言語、動詞射影、交差依存、2 実装の一致 | 06 Part I（commit d48beac1 で実行前に固定） | 実装 1: m ≤ 4、実装 2: 全 (2m)! 語順 m ≤ 4 | 事前 |
| R2-N1' | `r2_n1_m5_and_fin.py` | m = 5（実装 1 のみ）、有限語彙 G_fin の交差対応 | 06 Part I | m = 5; G_fin は m ≤ 6 の正則集合 n^m v^{m−1} w 全体 | 事前 |
| R2-A2 | `r2_a2_classes.py 10` | C_k の遺伝性、生成関数と列挙の一致、統計 | 04 | 分離順列 n ≤ 10（遺伝性は n ≤ 9） | 事前 |
| R2-E1 | `r2_ud_clusters.py <UD dir>` | 三動詞群の事前固定検定 | PREREG.md（commit 33125bc7 で実行前に固定） | UD 6 treebank（HEAD は PREREG 記載） | **事前固定** |
| R2-E2 | `r2_dryer_models.py <dryerorder/cldf>` | Dryer 再集計、LOFO 対数尤度、語族ブートストラップ | 10 §2 | 576 言語 | **探索的**（データは Round 1 で既見） |

データ: dryerorder @9f6b663（CC-BY-4.0）; UD treebanks（CC BY-SA 3.0/4.0）。いずれも本体は commit せず、集計値と最大 20 件の 213 例（今回 0 件）だけを保存する。
