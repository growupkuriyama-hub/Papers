# CY-A — 近似的代入可能性と合成誤差の一般理論
Round 0, 2026-12-05. 優先度94 / 100（研究投資の主観評価）。

## 動機と先行研究
Clark–Eyraud (2007) p.1743 [R1] は、文脈分布をより頑健な統計量で比較し、PAC的な学習に進む可能性を述べる。無限合同類の一様分離、稀な対照例が難点。これはAを直接動機付ける。
ただし確率的分布学習は既存。Shibata–Yoshinaka [R5] は正例と分布仮定の下のPAC型結果、Clark–Fijalkow [R6] はアンカー付きPCFGの追加曖昧性条件下のパラメータ推定、Clark [R7] は強学習の対象拡張。重み付きオートマトンではbisimulation pseudometrics [R9]、Hankel/SVDによる近似最小化 [R10,R11] がある。単純なTV距離による確率化、通常のLipschitz誤差の足し算、weighted Myhill–Nerodeだけでは旗艦にならない。

## 観測モデルの分離
M0: 言語上の正例列（iid、文長も課金）。M1: 観測された文を明示的な分解規則で文脈・部分構造に分解。M2: 文脈介入を選択してラベルまたは確率を取得（query）。M3: 真の内部状態、導出、確率をoracleから取得。各結果の使用モデルを明示し、M2/M3の定理をM0の学習保証と混同しない。
分布は句の条件付き出現文脈、文の重み、課題の出力分布のいずれか。これらは同一でない。出現サンプリング規則を固定（複数出現による重複、文長バイアス、正規化、支持の違いを明示）。

## Round 0の初等反例（独自のチェック、新規性未主張）
Proposition A0 (conditioning can destroy approximate substitutability).
For every 0<η<1 there is a finite stochastic word language with two live substrings a,b such that their normalized context distributions have total variation distance η, but the distributions of a# and b# have distance 1.

Proof. On distinct letters x,y,z,a,b,# put weights (1−η)/2 on xa and xb, and η/2 on ya# and zb#, with all other words of weight zero. For each substring count its unique occurrence in each eligible word, and normalize the weights of the resulting two-sided contexts. The distributions for a and b have common mass 1−η at (x,ε), and their residual masses η at (y,#) and (z,#), respectively. Hence TV=η. For a# and b#, the respective distributions are point masses at (y,ε) and (z,ε). Thus TV=1. □

意味：小さい平均的距離から任意のラッピング・条件付けの下での小さい誤差は導けない。これは有限正則支持で成立し、深い再帰やLLMを必要としない。条件付き確率の既知の不安定性の特殊例であり、独創的定理として数えない。

対照：重み関数 w に対し d∞(u,v)=sup_{l,r}|w(lur)−w(lvr)| とすれば、d∞(p u q,p v q)≤d∞(u,v) は文脈の部分集合への制限から直ちに従う。ただしこれは通常の正規化された条件付き分布のTVではなく、文の確率が小さい場合に距離が過度に小さくなる。均一な絶対誤差の保証だけでは学習可能性を説明しない。
また、正の質量をもつ同一の条件付け事象Eについて、TV(P|E,Q|E)≤min(1,2 TV(P,Q)/min(P(E),Q(E)))という粗い上界は三角不等式から得られる。質量下界が無い場合はA0が障壁。一般的な条件付け不等式であり、これ自体は新規性なし。

## 最初に攻める問題（未解決の候補、既知性未確定）
A1. 文脈への代入操作を部分作用とみなし、近似同値の局所証明書から、許容された合成・再帰での誤差を制御する最弱条件を探す。文脈の露出質量、分岐、型付け、再利用回数を独立にパラメータ化。全変動、最大対数尤度比、Hankelノルム等で保証対象と学習可能性を比較。正規化なしの単純収縮や加算誤差に還元されれば棄却。
A2. 02-v3のLG境界、03の圧縮数、06の露出を使い、同じ有限observer規模・局所誤差で大域的誤差/標本数が大きく異なる族を作れるか。代数の違いが真に必要か、単なる最小確率の差を固定して検査する。
A3. 近似代入の証拠が有限正例からどれだけ取得可能か。TV推定に必要な支持数、rare context、対照文の共起確率を計上。識別不能の下界と達成可能な学習器の上界を同じモデルで示す。
A4. 近似同値は非推移的。グラフの経路長で誤差が増幅し、連結成分全体をまとめられない場合がある。06/07のグラフと03の合成的分離を組み合わせ、誤差制約下の最小表示を特徴付ける。単なるmetric clustering/相互情報量・既知の近似合同に帰着しないかを監査。

## LLMとの接続（仮説）
代入の意味を「課題の最終出力が変わらない」に固定した上で、同じ部分計算が未見の外部文脈へ移るときの失敗を測定。訓練時の高頻度文脈と稀な文脈を操作、実際の誤差と予測上界を比較。局所表現距離のみを原因としない。

GO候補: 有限観測で検証できる非自明な合成誤差証明書＋鋭い反例/下界＋標本量の評価が揃う場合。NO-GO: 条件付き確率の標準不等式、weighted automataの近似最小化、既存PCFGの識別条件の単なる言い換えしか得られない場合。

参照: [REFERENCES](REFERENCES.md) R1,R5–R7,R9–R11,R13–R14.
