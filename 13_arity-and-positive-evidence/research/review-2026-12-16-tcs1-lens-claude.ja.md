# 論文13を TCS #1 の Reviewer 1・2 の目で査読する（2026-12-16）

- **対象**：「The Arity of Substitution and the Size of Positive Evidence」（栗山貴之、単著、TCS 通常論文を想定）。
- **版**：`growupkuriyama-hub/Papers` main `67c41e7a`（付録解消後、英語30頁）。行番号は各 `.tex` のもの。
- **基準**：TCS-D-26-00494 第1ラウンドの R1.1–R1.37、R2.1–R2.11（`01_fixed-h-cfg/response/response_round1.tex` の引用）と、それをまとめた `research/referee-taste-2026-12-14/REPORT.ja.md` の好み P1–P7。
- **手順**：本文（§1–8）を通読し、§3（一様簡約）、§4（二穴の充足）、§5（Crossing、Distinct powers、Few sites の良い三つ組と交差、Local period の帰納、One decomposition）、§6（境界の認識、困難族の CFG、Deleting one type）、§7.6–7.7 の証明を手で追った。§5 の Sites の計数と Local period の定数の大小関係は、論理の流れの確認にとどめた。
- 原稿は変更していない。
- **これは AI（Claude）による模擬査読である。人間の独立査読の代わりにはならない。** これまでの査読と同じ系列の目で読んでいるので、見落としの傾向も共有している可能性がある。

---

## 0. 結論（先に）

1. **主定理を崩す誤りは見つからなかった。** 追った箇所はいずれも、書かれた通りに再構成できた（§4 の記録 (R) と補題 4.5、§5 の Crossing の記録の単射性、良い三つ組から $X_iX_jY_iY_jz\equiv A^{2D}z$ を得る計算、One decomposition の露出冪等元の構成、§6 の $A^{R_0}B$ の境界認識は $A$ が原始語でなくても成り立つこと）。
2. **一番重い指摘は位置づけ（R2-M1）。** 定理 3.5 は「$\mathrm{Sub}_2(s)$ の言語は有界な一片で決まる」と述べている。Clark–Yoshinaka の概説（Core D、22頁）は、2次元代入可能性は「強すぎて役に立たない」と書いている。導入は二穴の比較を自然言語の一致（dog/barks）で動機づけているが、定理 3.5 はそうした言語が二穴条件をほぼ満たせないことを示している。動機と結果がかみ合っていない。
3. **R1 型の指摘は記号の衝突と、§5 の密度。** TCS #1 で R1.2・R1.33 が名指しした点が、そのまま当てはまる。
4. **推薦**：R1 は major revision、R2 も major revision（二穴側の意義の説明しだい）。編集者の統合判定の見込みは major revision。

---

## 1. TCS の採択見込み（この版で更新）

| 判定 | 見込み |
|---|---|
| デスクリジェクト | 5%前後 |
| 査読後に不採択 | 25〜30% |
| major revision | 50〜55% |
| minor revision・採択 | 10%前後 |

**改訂を経て最終的に採択される見込み：およそ60〜65%（目安50〜70%）。**

- 前回（60%）から少し上げた理由：検証範囲が狭まった。次数8（最も長い証明）と一様次数の系がなくなり、誤りが見つかりうる面積が減った。査読負担は TCS #1 を100として約90。
- 上げ幅を小さくした理由：今回の読みで、二穴側の意義について文献にもとづく具体的な攻め筋（R2-M1）が見つかった。
- 不採択の主因は変わらない。§5 の証明に穴が見つかることと、TCS #1 の審査結果である。

---

## 2. Reviewer 1 の報告（記述・厳密さ）

**Summary.** The paper classifies when positive evidence for typed substitutable MCFLs is polynomial in grammar size and rule thickness. The dividing line is the number of holes, and at one hole a commutation condition on idempotent fibres. The results are interesting and, as far as I checked, correct. The presentation is much denser than necessary in Section 5 and uses the same letters for many unrelated objects.

**Recommendation: major revision.**

**Major comments.**

- **R1-M1 記号の衝突（R1.2・R1.33 と同型）。** 同じ節の中での衝突が多い。
  - $h$：§4 では木の高さ（補題 4.1）と、部分木が通る run の数（223 行「$h\le f$ holes」）の両方。§5 では部分木の高さ。
  - $b$：§3 では星の個数 $b=3k_s+1$、§5 ではブロック長 $b=|A|$、Few sites の証明では添字 $a<b<c$、One decomposition の証明では半群の元 $a,b$。
  - $D$：§4 で $D=c\varpi$（83 行）、Few sites で $D=q_c-q_a$（period 173 行）、One decomposition で対の個数（period 266 行）、定理 2.7 の計数 $D_{\bar d,s,t,\mathcal C}$。
  - $\Lambda$：§4 の剰余の長さ（completion 176 行）と、Crossing・Few sites の語長の上界。
  - $\tau$：文法のパラメータ $\tau$ と、節点ごとの最短産出長 $\tau(v)$（completion 130 行）。
  - $Q$：語 $Q$（§3）、計数多項式 $Q_s(n)$、状態集合 $Q$。
  - $C$：検査 $C$、定数 $C$（period 215 行）、符号語 $C_\sigma$、$C_s$、$C_{\mathrm{rec}}$。
  - $r$：ランク上限と $r=2|\mathsf S|+1$（period 134 行）。$e$：露出した冪等元と、One decomposition 内の $e=a^{|T|!}$。
  - 対応：衝突表を作り、局所的な定数は補題内の名前にするか $O$ 記法に吸収する。
- **R1-M2 §5 の密度。** Sites・Few sites・Local period は正しいと思うが、一文に複数の推論が入っている。
  - Local period の「for large $C$」（period 215・230–236 行）は、Few sites の定数が $C$ によらないことに依存している。この依存を式で一行書くこと。
  - $O_{s,A}$ の $A$ が、One decomposition で選ぶ有限個の基底に限られることを明記すること。
  - Sites の証明の「Group the counted nodes」以降（period 108–117 行）は、何が等しく何が異なるかを列挙すること。
- **R1-M3 定義のない語。** 「reduced positive binary CFG」の reduced（period 68・198 行。trim の意味か）、「ordinary yield」（completion 44・129 行。typed との対比）、「change」と「cover」の範囲（period 67 行の段落にまとめて定義されているが、後で参照するときに戻りにくい）。いずれも Definition にすること。
- **R1-M4 例 3.6（交差する成分）。** 「$L\in\mathcal S_f(s)$ for every $f$」の論証が四文しかない。導入の看板となる例なので、文脈の左右の比較と個数の差の移り方を、補題の形で一段落にすること。

**Minor comments.**
- 要旨の「thickness」は規則厚み $T$ を指す。TCS #1 の読者は $\tau_G$ を想定するので、要旨か導入の最初で区別すること。
- 節の題が疑問文（§3「Which spellings survive?」、§4.1 の「How many lengths can one subtree realize?」）。TCS の慣例では平叙文が無難。
- 定理 2.6 の直後の注（classification 560–569 行）は主張と注釈が混ざっている。R1.31 の好みに合わせ、主張と無関係な部分は削るか後ろへ。
- 例「A long typed yield with a short representative」（learning 190–205 行）は必要か。R1.32（自明すぎる例・補題）の観点から削除候補。

---

## 3. Reviewer 2 の報告（位置づけ・意義）

**Summary.** In my report on TCS-D-26-00494 I asked where polynomial evidence ends. This paper answers the question at one hole by an exact condition, and adds a two-hole side and independent regular tests. The one-hole classification is a genuine contribution. My concerns are about the two-hole side and about the relation to the literature.

**Recommendation: major revision.**

**Major comments.**

- **R2-M1 二穴の条件の強さ。** 定理 3.5 により、$\mathrm{Sub}_2(s)$ のすべての言語は長さを保つ書き換えで有界正則言語 $B_s$ に落ち、所属は $L\cap B_s$ で決まる。Clark & Yoshinaka の概説は、2次元代入可能性を「強すぎて役に立たない」とし、一語言語 {aaabaaa} すら満たさない例を挙げている。
  - したがって「二穴なら多項式」は、条件の強さからある程度予想される結論に見える。有界言語についての既知の手法（Ginsburg–Spanier、Parikh）から短い証拠が出ないのか、なぜこの上界が自明でないのかを説明すること。
  - 導入の dog/barks の動機づけは、二穴の比較が自然言語に向くと読める。定理 3.5 はむしろ逆を示している。二穴側は「二穴の比較がなぜ強すぎるかを定量化した結果」として位置づけ直すほうが正確である。
  - 概説の指摘を引用すること。型付けがこの強さを和らげない（定理 3.5 はどの $s$ でも成り立つ）ことも明記すること。
- **R2-M2 著者自身の先行研究との関係。**
  - TCS #1：本稿は TCS #1 が残した問いに答え、困難族と Deleting one type（TCS #1 命題 6.4(i)(iv)）を再利用している。この点は本文に書かれていて良い。ただし TCS #1 は審査中なので、一穴の分類がなぜ TCS #1 の改訂に入らないのかをカバーレターで説明すること。
  - arXiv:2605.11644（MCFG の有限観測）：著者の MCFG 論文が arXiv に出ているなら、引用して差分を明示すること。§2.4 の局所群の段落（classification 646–652 行）は内容が重なりうる。
- **R2-M3 文献が薄い（17件）。** 少なくとも次を検討すること。
  - de la Higuera (1997)：多項式の特性集合という評価の枠組みそのもの。
  - Yoshinaka (2008)：$(k,l)$-代入可能な CFL と多項式データ。
  - Clark & Yoshinaka（概説）：R2-M1 の引用元。
  - Clark (2010)、Kanazawa & Yoshinaka (2017)：有限文脈・有限核性質。
  - Osherson–Stob–Weinstein ほか：意味的固定列の出典。
- **R2-M4 測度。** 下界は一つの長い文 $w_n$ による。文脈を共有する記述（直線プログラム）で例を測れば $w_n$ は $O(n)$ に圧縮される。展開長を主たる測度にする理由を一文で述べること（TCS #1 の改訂で採った立場と揃える）。

**Minor comments.**
- 系 2.9 は判定可能性だけを主張している。全検査の場合の計算量（以前の版では NL 完全）を一文で注記するか、「決定可能」で止める理由を述べること。
- 定義の $d$-文脈は内側の空白を正の語に限っている。Yoshinaka (2011) の原定義も同じ制限を持つことを一言添えると、自明な変更ではないと分かる。

---

## 4. 編集者の統合判定の予想

**Major revision。** R1 は記述、R2 は二穴側の意義と文献。どちらも改訂で応えられる。数学の誤りの指摘がなければ、不採択に傾く要素は R2-M1 への答え方しだいである。

## 5. 投稿前に直すと効く順

| 優先 | 対応 | 効果 | 手間 |
|---|---|---|---|
| 1 | R2-M1：Clark–Yoshinaka の指摘を引用し、二穴側を「強さの定量化」として位置づけ直す。導入の動機づけを調整 | 不採択リスクを直接下げる | 小〜中 |
| 2 | R1-M1：記号の衝突表と改名 | TCS #1 の R1 の好みに直結 | 中 |
| 3 | R2-M3：文献の追加 | 機械的に済む | 小 |
| 4 | R1-M3：reduced・ordinary・change・cover を定義に | 小さい | 小 |
| 5 | R1-M2：§5 の定数の依存を明示 | 査読の読みやすさ | 中 |
| 6 | R2-M2：arXiv:2605.11644 の公開状況を確認し、必要なら引用 | 重複の指摘を防ぐ | 小 |
