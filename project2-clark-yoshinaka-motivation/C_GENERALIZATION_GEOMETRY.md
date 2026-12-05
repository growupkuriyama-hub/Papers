# CY-C — 分布的汎化の幾何学・統計的限界
Round 0, 2026-12-05. 優先度95 / 100。最初の集中候補。

## 動機・先行研究
Clark–Eyraud 2007 p.1743 [R1] は、ランダムに得たデータで一部分だけが違う対照文を観測する確率が小さいことを指摘。Shibata–Yoshinaka [R5] は確率文法に関する正例PAC型学習を既に扱う。必要データの「大きさ」と「出現確率」を分離する。
Chang et al. (ICLR 2026) [R13] は合成課題のpattern matchingを部分の機能的同値に基づく代入で分析し、学習データ量と汎化を予測する。今回確認したのは公式会議要旨とarXiv書誌・要旨であり、全定理を精読していない。2026-11のComposition Equivalence / Module Coverage [R14] も近い。これらを既知の競合理論に据える。

## 既存資産
06: 矩形露出のグラフ連結性、積の断片化、アフィン/整数格子、laminar supportとordered schedulingの障害、Horn nonlocking、臨界マッチングの配置。07: X_{k,r} で同一目標・observerについて固定CFG構成器k^r、fan-out2構成器1+r(k−1)という正確な特徴標本数。08: 高階VCの箱型障害とobserver-sensitive capacity。ただしPAC_nのfull slicesは多数/無限ラベルを含み得る。09: witness長とcapture条件による正例学習の下界。
過去の言語学探索のA.2/A.3は固定深さ、A/B可視条件、固定constructor。深さ混合A.5は障害。元報告はproject2-research-archive/08-existing-theorems-competition。人間の学習の一般結論は導けない。

## 最初の数学的急所
C1. 同一の有限目標、固定再構成器 B、iid分布 P に対し
  N_B(P,δ) = inf{n: Pr[B({W_1,...,W_n})=L] ≥ 1−δ}
を定義する（有限L、単調かつsoundなB、W_i iid P、集合化はBの仕様）。観測語数・総トークン長・実行時間は別々に測る。特徴標本の最小サイズとランダムなlocking timeを分離する。
C2. 06の完全二部fiber graphに対応する必須露出をランダム辺出現に置換。単純なcoupon collector、既知random graph connectivity、Changのsubstitution graphの結果と比較。一般の多次元・laminar配置の相関を扱う場合に初めて新規性が残るか検査。全グラフ連結性を仮定で与えない。
C3. K10={0000,0001,0010,0111,1101}, K13={0000,0001,0110,1011,1110} の座標置換。06の固定fan-out2 trace/reconstructionの定理に対応する条件で比較。標本数、格子、全単純な被覆統計を揃え、競合coverageモデルが同じ予測なのにlaminar/Horn予測が異なる対を探す。存在はまだ証明していない。見つからなければ新規性評価を下げる。
C4. 08をslice観測から有限トークン点観測へ移送できる条件。普通のPACやGoldとラベル数・アンカー数を混同しない。exact、平均誤差、worst-case/OOD誤差を分け、同じ観測予算で上下界を比較。
C5. 無限目標への拡張では exact event の有限サンプルでの達成を当然視しない。文長分布、代表長、稀な型の質量が重要。Pに最小質量を仮定するなら、その依存性を隠さない。

## Round 0の初等的下界（新規性なし）
If a monotone sound set-driven constructor requires a particular witness w of mass p∈(0,1) in every locking set, then the probability of not locking after n iid words is at least (1−p)^n. Therefore N_B(P,δ)≥log(δ)/log(1−p). Proof: missing w precludes locking. □
これは必要語の観測下界であり、任意学習者についての下界ではない。二つの目標分布が稀な事象の出現まで同じ観測列を与える場合は二点法を別途使う。rare witnessの標準的な障壁を除いても露出/配置による追加コストが生じることが本研究の狙い。

## 実験方針
まず正確なsymbolic closureと競合coverageを実装比較。その後で小規模Transformer/Mamba等の訓練（別途のLLM応用研究と連携）。同一データ量・語彙・順列・重複回数で評価。訓練外の組合せの個別誤答、Horn invariantの予測力、最小対の追加サンプルによる改善を測る。自己注意はfan-out2制約を持たないため、定理の移送を前提としない。
GPU/有料APIは前提にしない。実験は今回未実施。

GO: 同一の既存指標・予算で異なる汎化を予測する数学的な分離、ランダム観測の鋭い上下界、独立実験による識別。NO-GO: 連結性・coupon collector・既存coverageの言い換えのみ、あるいは人工の固定constructorだけで新しい一般問題がない場合。

参照: [REFERENCES](REFERENCES.md) R1,R5,R13,R14,R16.
