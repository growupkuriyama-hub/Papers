# S2 — 総長の算術と Table 1
L480–486, 753–767, 782–785, 861–873 を照合。|w_i*|+1=3·2^i−1、|u_i|+1=2i+2。和は 3(2^n−1)−n + n(n+1)+2n = 3·2^n+n²+2n−3。正しい。
H_n の production 寄与は type 1 の lexical 2 と (n−1) 個の binary 各5、type ζ の i=1 の unary 4 と i≥2 の各 3·5+2·4=23。合計 28n−22（≤5(6n−4)）。よって指定表示の総長は厳密に 3·2^n+n²+30n−25。これは最小値ではない。
F_n の start rules は深さ d に 2^d 個、各長3d+3（L815–846）。総寄与 Σ_{d<n}(3d+4)2^d=(3n−2)2^n+2。内部規則の寄与 9(n−1)+2、文脈寄与 Σ_{k=0}^{n−1}(2(n−k)+1)+1=n²+2n+1。総長 (3n−2)2^n+n²+11n−4。従って Θ(n2^n)。G_n は規則 O(n)、文脈・核 O(n²)、s_U 型付き文脈も同様（L750–752, 885–889）。
L1009–1027, 1109–1152: 核下界 2√(3·2^n−n−5)≥2^{n/2} for n≥2（4(3·2^n−n−5)−2^n=11·2^n−4n−20>0）。文脈下界 2^{n/2}。どちらの最適指数も未決。L229–234, 869–873, 1646–1655 の open question は整合する。

## I03 MINOR (L238–252)
表の L_n O(n²) は product と total の双方に成立するが列内で尺度を明記。kernels, any observer の L_n 欄は s_U のみの主張なので行名を「typed kernels (L_n: s_U; M_n: arbitrary s)」に。M_n の same lower bounds は product と total を明記。Rec_s の L_n は引用先の characteristic data の意味に限定し、収束時一般の Gold 下界と誤読させない。表の p 幅合計15.3cm＋列間隔約0.84cm が letter 1in margins の幅約16.51cm に近いため誌面クラス移行時に再組版必須。学習行の数式は S3/S5 にて確認。

## I04 MINOR (L861–872)
算術は正しい。より再現可能な形として production 寄与 28n−22 を書くことを推奨。'lies between 2^{n/2} and 2^n up to constant factors' を Ω(2^{n/2}) and O(2^n) にする。'which side is smaller' は両側の最適値の比較であり表示同士ではないと明示。
