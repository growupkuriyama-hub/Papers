# 収集計画　情報源16〜19（提案）
2026-12-15。Research-Library の catalog.yaml 172タイトルとREADME、Stage 5 の原典記録を照合。識別はタイトル・主題ベース。別版・未登録所蔵はあり得る。以下の番号は合本案。本文確認は指定箇所の閲覧を指し、査読済みの刊行版と同一の番号とは仮定しない。研究ノートのみで原稿の引用には未採用。

## 16　語の圧縮を「合同と制約」に絞る
1. **最優先・既蔵 REF-04-09** Makoto Kanazawa, Tobias Kappé, *Decision problems for Clark-congruential languages*, [arXiv v2, 2018](https://arxiv.org/pdf/1805.04402)。pp.4–5 定義3・補題4–6、pp.7–9 補題8–11・定理12の関係を確認。変数ごとに一つの統語類という条件を型分割で得られる。最小導出語で作る書換えと任意の分布代表を峻別。完全合流や多項式長は保証されない。候補1・3。
2. **高・追加** Volker Diekert, Artur Jeż, Wojciech Plandowski, *Finding All Solutions of Equations in Free Groups and Monoids with Involution*, Information and Computation (2016), [無料稿](https://arxiv.org/pdf/1405.5133) p.12 定理1確認。自由モノイドの正則制約付き方程式の解全体の有限グラフ。候補5の偽境界テスト用。解の短さや分布同値の方程式には拡張しない。
3. **中・追加** Artur Jeż, *Recompression: a simple and powerful technique for word equations*, STACS 2013, [長版](https://arxiv.org/pdf/1203.3705) p.10 定理1確認。ブロック圧縮と境界をまたぐ対の処理。変数の同一性は統語合同に直結しない。候補3・5。
4. **中・追加** Moses Ganardi, *Compression by Contracting Straight-Line Programs*, ESA 2021, [無料稿](https://arxiv.org/pdf/2107.00446) p.3 定理1確認。線形サイズ、定数右辺長で元の各変数の語を保存。候補3で外部資料の探索を打ち切る基準にもなる。保存される語と元のCFGの差し替え可能な出現は別。
5. **低・追加** Dominik Kempa, Tomasz Kociumaka, *String Synchronizing Sets: Sublinear-Time BWT Construction and Optimal LCE Data Structure*, STOC 2019, [無料稿](https://arxiv.org/pdf/1904.04228) p.4 定義3.1確認。周期が閾値の1/3以下の内部は同期点が空になる条件を持つ。候補5の境界用に限定。長い周期内部で Sites を生成する目的には逆向き。

## 17　矩形被覆と切断（最初に作る）
6. **最優先・追加** Stefan Mengel, Harry Vinall-Smeeth, *A Lower Bound on Unambiguous Context Free Grammars via Communication Complexity*, Proc. ACM Manag. Data 3 (2025), [v2](https://arxiv.org/pdf/2412.03199) §3 p.6 定義5・命題7とその証明を確認。長さ n の語だけを生成する CFG で平衡矩形の個数は高々 n|G|。被覆には非曖昧性不要、互いに素にする主張には必要。対象語だけ等長でも仮定を満たさない。候補2。
7. **高・追加** Benny Kimelfeld, Wim Martens, Matthias Niewerth, *A Formal Language Perspective on Factorized Representations*, ICDT 2025, [公式PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol328-icdt2025/LIPIcs.ICDT.2025.20/LIPIcs.ICDT.2025.20.pdf)。定理3.8、3.9、4.10確認。一様長の表現と位置の分離、可変長への拡張を区別。対応先は有限言語を扱うECFGで、再帰CFGの指定出現に対応することは追加の仕事。候補2・4。
8. **既蔵再利用** REF-15-03 Filmus、REF-14-02 Ogden–Ross–Winklmann、REF-14-03 Yamakami。前回 NOTES の位置・語長・頻度の不一致を先に読む。既知の一般交換補題だけを再試行しない。

## 18　応用系は対照資料
9. **低・追加** Mohammad Rifat Arefin, Suraj Shetiya, Zili Wang, Christoph Csallner, *Fast Deterministic Black-box Context-free Grammar Inference*, ICSE 2024, [無料稿](https://arxiv.org/pdf/2308.06163)。冒頭・TreeVada の構造化とオラクル利用を確認。候補5の入れ子や誤整列のテスト生成向き。SEQUITURは文字列の圧縮、GLADE・ARVADAは問い合わせを伴う実用的推論の比較候補。これら三件は今回本文未確認。LCFRS教師なし解析・SATも反例生成に限定。正例のみの全称保証には使わない。次回直前に合本を作る必要はない。

## 19　新設推奨　導出木の次元・非可換な値と部分的な消去
10. **最優先・既蔵** REF-05-01 Polák *Syntactic Semiring of a Language*、REF-07-01 Pin 第V章、REF-04-09。候補1・3で集合の和と連接、積が非零のときだけ許される消去を対比する。今回Polákは目録のみ、Pinは前回の照合を継承。体の線形ランクをブール被覆数と同一視しない。
11. **高・追加** Javier Esparza, Stefan Kiefer, Michael Luttenberger, *Newtonian Program Analysis*, JACM 57(6), Art.33 (2010), [著者PDF](https://archive.model.in.tum.de/um/bibdb/esparza/JACM-EKL.pdf)。§§6–7 の導出木による近似と可換冪等半環での収束の適用条件を確認。候補4。乗法の可換性を仮定できる部分を明示するまで適用保留。
12. **中・追加** Javier Esparza, Pierre Ganty, Stefan Kiefer, Michael Luttenberger, *Parikh’s Theorem: A simple and direct automaton construction*, [2010年公開稿](https://arxiv.org/pdf/1006.3825) p.3 定理1.1確認。変数数 n、次数 m で幅 nm+1 の構成は Parikh 像を保存。可変 n に対する定数幅とは異なる。候補4・6。
13. **高・既蔵** REF-14-05 *Rational Index of Bounded-Oscillation Languages*, [2020年稿](https://arxiv.org/abs/2012.03567)。今回ウェブでは本文を再取得できず。固定言語に対する評価を文法一様と読まない。関連する旧研究 ASTRA FRESH START I は private README の要約を確認。意味的 Strahler 次元を固定する条件付き結果を繰り返さない。REF-14-07 Ginsburg–Spanier も既蔵。候補4・6。
14. **高・既蔵** REF-15-04 Berstel–Perrin–Reutenauer *Codes and Automata* §§1.3,10.1–2 は前回の調査を使用。候補1・5。同期遅延は任意の外部語に対する保証を含まない。

最小調達は6、7、2、11の順。既蔵1を最初に読む。刊行情報が未確定のものは公開稿を使用。正式引用前に刊行版の番号・頁を再照合。私蔵PDFを公開リポジトリへ複製しない。
