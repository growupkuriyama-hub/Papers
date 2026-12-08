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
