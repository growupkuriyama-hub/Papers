# code/ — 再現手順

すべて Python 3（標準ライブラリのみ）。乱数を使うものは seed 固定（20261204）。

| スクリプト | 検査する主張 | 実行 | 出力 |
|---|---|---|---|
| `conservation_check.py` | 定理 C の等号（最適学習器の和 = 1 + 2(1−(1−ρ)^m)）。ρ ∈ {1/2, 1/10, 1/1000}, m ≤ 7 は厳密有理数、ρ = 1/3, m ≤ 2 は全学習器の総当たり | `python3 -I conservation_check.py` | `conservation_check_output.txt`（`ALL EQUAL`） |
| `exchange_law.py` | 定理 E の有限和と lgamma 形の一致、上下界、k_D に対する単調性、中心化モデルの近似、回復時間、誤導確率 (1−ρ)^{m*} の厳密値と Monte Carlo の一致 | `python3 -I exchange_law.py` | `exchange_law_output.txt`（`ALL CHECKS PASSED`） |
| `critical_bias_table.py` | 系 E2 の臨界バイアス b* = Φ(n_δ − 1) と上下界の表 | `python3 -I critical_bias_table.py` | `critical_bias_table_output.txt` |
| `toy_grammars.py` | 事実 F1・F2（非曖昧性・分離）、命題 R（G2′ 上の構造依存規則 = 線形規則）、代入可能性の文脈の証人（深さ ≤ 2、1,144 文） | `python3 -I toy_grammars.py` | `toy_grammars_output.txt`（`ALL CHECKS PASSED`） |

注意：
- Monte Carlo（`exchange_law.py` 6）は二項分布の代わりに、最初の直接例までの待ち時間を幾何分布で直接生成している（厳密）。FR1 の反例を見つけた初版（Poisson 近似で k_D, k_Q を生成）はこの節に置き換えた。初版の出力値は `09` FR1 に転記してある（`poisson()` 関数は残置、未使用）。
- 有限の列挙・有限の m での確認は、無限族についての証明の代わりではない（`[EXPERIMENT ONLY]`）。証明は `05`–`07` を参照。
- 玩具族の語彙（the boy who is swim など）は英語として不自然だが、統語骨格だけが意味を持つ。
