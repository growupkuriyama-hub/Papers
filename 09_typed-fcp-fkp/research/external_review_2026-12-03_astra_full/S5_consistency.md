# S5_consistency

§5 の 5.1–5.5 との接続。5.1 の印別 H_n を用いると上限は very weak kernel/strong typed context の異なる SPP から得られる。5.2 の長い右辺は production count を除く積で有効。5.3 の算定は S4。5.4 の不利は s_U と未削除語の組合せに限定され、パリティとの比較は矛盾しない。5.5 は1標識の最短長が 3·2^{n−1}、核長はそれ以上。無型の文脈では非空収量の最深節点を取り、ρ+ℓ に下界を与える。J_n による両方の上界は多項式因子内。

7.2/7.3。ε のない非空ターゲットで S を外し sample words のラベル全部を初期とする。binary は2.1、unit は観測型と共通文脈の一致から同じ閉包、初期成分は L 内。n≥2、有限 K⊆M_n、再構成が正確、M_n∈Ccf_s を全て要する。|N|≤Σ|w|(|w|+1)/2≤‖K‖²/2、ρ≤2、κ≤‖K‖ から4.5を適用。特性標本には K 自身を投入。型を細かくする場合の包含の向きも正しい。これは総量の下界で単独語長の下界ではない。

7.5。n≥2、r,k≥1、i 以降文法自体が一定。d=‖D_i‖≥2。非空部分集合 K（|K|≤k）は順序付けと最後の要素の反復で k-tuple に単射、型は K で一意。空因子を数えても |Sub(D_i)|≤d²。直近の reset の H の同一 datum 内に端末ブロックが非重複で現れ、ρ≤d+r。これで 4.5 と7.1（無型は Fact 2.3）より (d+r)d^{2k+1}≥|R|。パラメータ固定のときだけ n について指数的と読める。有限 M_n の被覆完了後は reset が必要なら一度行われ、その後は更新対象集合も一定。

7.6。n≥2 だから M_n に二項角括弧を含む語がある。安定文法はそれを生成し、端末ブロックは reset の D_t 由来なので当該括弧の出現があり、rank 2 のブロック列が候補になる。D_t の任意の語の根において、単項ならその対、二項なら標識付き兄弟を固定した文脈の商はレベル n−1 全体（逆向きには5.5の穴の整列の議論）。無型規則の唯一の違反は左右とも w*_{n−1}。s_U 型付き候補では左の型1にこの語が必要、右の標識付き成分も n≥2 で非空。安定以降の全規則は有効なので、いずれの候補も既に標本の因子で落としている。r≥2、k≥1、無型または s_U のみ。4.5に基づく議論ではない。

原典は WoLLIC 2023 の著者版 §3.2, pp.11–15（https://makotokanazawa.ws.hosei.ac.jp/publications/wollic2023.pdf 、DOI 10.1007/978-3-031-39784-4_1）。Algorithm 3 は全候補規則を有効性で選び、r,s を分けて数え、Q は有限テスト上で等価な商の最小代表を残す。安定後は全規則が有効（Thm 7）。最終 J にあるレベル n−1 の商を代表する atom は、全データ段階で当該商と一致（どの非空の context quotient も Sub(L*) 内）。安定後のその atom は安定段階にもあり、無効な二分候補を落とすために w*_{n−1}∈Sub(D_i) が必要。これは一般の安定時下界。続く短い開始標本との組合せには追加の演算が必要。

原典 (d†′) は、初期集合 D の後で D′、一語 t、D″ を順次選べるという入れ子の保証で、各語の長さを上から抑えていない。短い D={d}、n≥5 では (n+1)^2<3·2^{n−1}−2。指定された追加集合だけを順に列挙し、後から正提示へ延長する選択が許されるので、D′∪{t}∪D″ 内の少なくとも一語が長い。一般の任意の途中データの存在だけから、指定された追加集合中の長語とはいえない。

### Q08 · FALSE · main.tex L1695–1705

∩だけを許した Algorithm 3 にまで短い初期語による H_n の表示を拡張している。反例となる許容演算集合 Γop={∩}。各 guarded expression は原子的な文脈商の有限交差にすぎない。全原子が長さ≤(n+1)²の一語の文脈なら H_n 上の無型 context SPP で ℓ≤(n+1)²。6.7 は 2^{n−2}≤(ℓ+1)Σ|α| を要求するが n=20 では右辺≤442·4·116=205088<262144。ゆえにこの短い開始語の主張は当該一般性では成り立たない。識別単独の否定ではない。固定版 extended_theorem8_hypotheses の仮定にも inter, compl, empty, concat, letter unaryOpen が明記されている。

修正案　Keep the stable-output lower bound for ∩∈Γop. Start a new sentence for the short initial datum requiring intersection, complement, the empty language, concatenation and the opening-mark letter. Write Σ*=complement(∅) and display the guarded expression of cost 8.

### Q09 · GAP · main.tex L1697–1705

normalized atoms と一語の二乗上界への橋渡しがない。原典の Theorem 8 はこの特定データを構成しない。商の最小代表は左右の順序に依存する。原典では E_i=Sub(T_i) なので w*_{n−1} は一般には入力語そのものではなくその因子。

修正案　Give the two order cases: use u_n if unary-open is first, otherwise b₀=a, b_{i+1}=[b_i u_i], |b_i|=(i+1)², with the left-spine atoms. Justify minimality under the source order or cite the fixed normalized_expression_presentation proof explicitly. Write ‘a factor of a datum’ and specify the union D′∪{t}∪D″.

8.1(a) は同型核規則を加えて弱型閉包を実現。(b) は型を粗くしても核の同質性を保ち3.5を往復できる。(c) は refinement grammar の各成分を細 fibre に交差し、SPP と strong で閉じる。weak FCP の単調性や真包含を結論していない。L1764–1767 は引用された無型での非包含からの正当な系で、削除した『細分化の真包含』の取り残しではない。A–D の全参照を点検し D は各所でタグを指す。TeX の ref/eqref の未定義 0。旧ラベル3種・appendix は 0。

組織面では L347–356 は§4末の逆方向を予告しない（Q06参照）。ℓ,κ,ρ の役割は一貫する。3.4 は文脈長を定義するが文字 ℓ は L598 に置かず序論で導入。R,T は capture の単語、T_d は grammar frame、t_i は tag と learner の入力の両方、♯ は adjoined identity とタグ族の添字。いずれも局所的には区別できる。Algorithm 3 では s が morphism と terminal-block bound、Γ が端末字母と原典の演算集合を指し得るため、演算集合を Ω、ブロック長を b、字母を Γ と明記すると Q08 の条件を正確に書ける。§§5,6,7,8 の冒頭は内容どおり。
