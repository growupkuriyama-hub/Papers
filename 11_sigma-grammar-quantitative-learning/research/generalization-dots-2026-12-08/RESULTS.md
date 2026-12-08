# 有限検査（証明ではない）

実行: `python3 -I check_fibres.py`。乱数種は固定。元の報告の母集団は再現していない。

```text
random morphisms d=2..5, alphabet size=2..4 (seed 20261208): {'LG': 19, 'rotations': 10, 'nonLG_F': 43, 'nonLG_notF': 106}
random onto unary/binary trees, d=3..5 (seed 20261209): {'nonLG_notF': 36, 'rotations': 0}
onto two-state signatures (one unary, one binary, one/two leaves): 160 ; non-LG: 140 ; exact T agreement
two-letter Brandt F roots: {'(0, 0)': (0, 1), '(1, 1)': (1, 0)} ; rotations: 2
n=1: Brandt coded |L|=2, excluded=8; U1 short minima=1,3
n=2: Brandt coded |L|=6, excluded=20; U1 short minima=1,5
n=3: Brandt coded |L|=42, excluded=44; U1 short minima=1,7
three-letter Brandt, ambiguous filler: all n=1..3 checks pass
three-letter Brandt, diagonal generator: all n=1..3 checks pass
positive control: ordinary missing rectangle detected
```

原稿照合：二文字 Brandt の位相・空語除去と規則厚さ、対角文字つき符号 L4 の半ブロック、同一根 AND/OR の二元部分作用は、計算とは別に独立の読み直しを実施。有限検査の出力はこれらの一般証明の代わりではない。
same-root ternary AND/OR (one leaf), n=1..3: 144 complete finite partial-action checks

最後の行の 144 例は、有限な構文状態系で可能な実観測型つき部分作用を閉包し、同じ入出力対・同じ実型をもつ作用が一致するかを検査したもの。実行は `python3 -I check_and_actions.py`。全レベルの証明は TWO_STATE.md。

## Brandt 全分類の続報

`python3 -I check_brandt_boundary.py`（標準ライブラリのみ）。[実行ログ](BRANDT_CHECK.log)。
- 三頂点の単純有向グラフを全列挙。強連結144個・分岐辺の対504組から21種の符号を得て、任意の3ブロック列の全因子で位相条件を検査。
- そのうち構造を変えた7例、別途の不等長・共有帰路、並行ループ、一頂点の例で、$n=1,2,3$ の全因子の分布を比較。群ラベルには $S_3$ の非可換な元も使用。型フィルタ前と後を両方検査。
- 陽性対照は前後の識別条件を満たすのに混合因子が二つの位相をもつ壊れた符号を検出。これは位相条件の検出器の対照であり、符号化定理への反例ではない。
