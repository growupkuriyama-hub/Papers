# Round 2 code — 再現手順

Python 3 標準ライブラリのみ。`code/` で実行する（自作コードなので `-I` は付けない。`fgrammar.py` を同じディレクトリから読み込むため）。

| スクリプト | 内容 | コマンド | 出力 |
|---|---|---|---|
| `fgrammar.py` | 文法族 F と変種（POSS, LDX, PUT）、Earley 認識器、長さ上限つき全列挙 | （モジュール） | — |
| `exp1_exact_closures.py` | 文脈の形ごとの閉包 C† の厳密計算（定理 A, 命題 C, X, I） | `LMAX=16 KCTX=8 python3 exp1_exact_closures.py` | `exp1_output_L16K8.txt`（既定の長さ 12 は `exp1_output.txt`） |
| `exp2_learners.py` | 有限標本での ∃ 合成・∀ 合成（観測のみ / MQ）学習器（seed 1–3） | `python3 exp2_learners.py` | `exp2_output.txt` |
| `exp3_pairs_and_shortcuts.py` | 文頭×文末の全文脈対の検査（A2′）、局所窓の近道の存在判定 | `LMAX=16 KCTX=8 python3 exp3_pairs_and_shortcuts.py`；深い近道検査は `LMAX=24 SKIP_A=1 WMAX=6 python3 exp3_pairs_and_shortcuts.py` | `exp3_output.txt`, `exp3_shortcuts_deep_output.txt` |
| `exp4_waiting_times.py` | 健全な学習器の待ち時間（seed 20261204、2,000 回） | `python3 exp4_waiting_times.py` | `exp4_output.txt` |

実行時間はいずれも数秒（長さ 24 の近道検査で約 1 分）。有限列挙は長さ上限の内側でだけ厳密。
