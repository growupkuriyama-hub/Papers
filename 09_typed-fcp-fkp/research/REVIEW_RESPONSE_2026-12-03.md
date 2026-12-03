# 2026-12-03 の全体査読（Astra S0–S7、ChatGPT S8–S9）への対応

- 対象：`265762a` の `main.tex`。査読のまとめは [`REVIEW_SUMMARY_2026-12-03.md`](REVIEW_SUMMARY_2026-12-03.md)。
- 著者の判断（2026-12-03）は次の三つ。
  - Q14 の下界は命題として入れる。
  - Lean の申告は論文から削除する。
  - 必ず直す 10 件に加えて圧縮も行う（付録への移動は控えめにする）。
- 英語版は 31 頁（前と同じ）、日本語版は 27 頁（CI でビルド成功）。新しい命題と表の行が増えた分は、序論・結論・注意 5.3 の圧縮で吸収した。日本語版も一対一で追随し、ラベル・環境の並び・引用が英語版と一致することを確かめた（CI でビルド）。
- 番号が変わった。旧版からの対応は次のとおり。

| 旧版の番号 | 新しい番号 |
|---|---|
| 定理 4.7 | 定理 4.6 |
| 命題 4.6 | 系 4.7 |
| 命題 6.3〜補題 6.9 | 命題 6.4〜補題 6.10 |
| 定理 6.10 | 定理 6.11 |
| — | 命題 6.3（新） |

## 指摘と対応

| id | 対応 |
|---|---|
| Q08 (FALSE) | Algorithm 3 の段落を二つに分けた。<br>(1) 安定時の下界：$\cap$ を含む任意の演算集合で成り立ち、$w^*_{n-1}$ は「あるデータの因子」になる。<br>(2) 短い最初のデータ：演算集合が $\cap$、補集合、$\emptyset$、連接、文字 $\Lce$ を含む場合に限る。$U=\overline{\emptyset}$ として成分 $\{c_i\}\Lc\cap U\Lce U$ を書き、演算は 8 個以下と明記した。 |
| Q09 (GAP) | 商の代表の順序（長さ辞書式、左の文脈が先）のもとで最小の代表が一つの語 $d$ に現れることを、二つの場合に分けて書いた。$\Lce$ が先なら $d=u_n$、そうでなければ $d=b_n$（$b_{j+1}=\Lfl b_ju_j\Rfl$、$|b_n|=(n+1)^2$）。(d$^{\dagger\prime}$) の量化は $D'\cup\{t\}\cup D''$ と明示した。 |
| G07 | 同じ段落に一文を加えた。ブール演算だけなら、定理 6.8 の後の注意により $n\ge20$ で $H_n$ に短い原子の SPP はない（$((n+1)^2+1)\cdot4(6n-4)<2^{n-2}$）。 |
| Q12, G06 | **Lean の申告を論文から削除した。** 削ったものは次のとおり。<br>・Abstract の最後の一文<br>・序論の「Formal verification」段落<br>・Data and code availability の Lean の部分<br>・AI 利用の申告のうち Lean の開発と、形式化の範囲への言及 |
| Q14, G09 | **新しい命題 6.3（at least two marks）** を注意 6.2 の直後に置いた。主張は次のとおり。<br>・$n\ge3$ で、$L^{\ge2}_n$ のどの核の提示も積 $\ge3\cdot2^n-n-10$、全長 $\ge2\sqrt{3\cdot2^n-n-10}$。<br>・注意 6.2 の $t$-型付きの文脈の提示は全長 $O(n^2)$。<br>証明は捕獲 (4.1) を直接確かめる。$x=\Lfl\Lce\ta\Rce\Lce\ta\Rce\Rfl$、$x^\circ=\Lfl\Lce\ta\Rce\Lfl\ta\ta\Rfl\Rfl$ とし、最右の高さ 2 の節点を使う。検算は `tools/check_two_marks.py` で、$n\le5$ で例外がちょうど一つ、$|R|=0,11,34,81$（$n=2..5$）。<br>あわせて次の 3 箇所を「どの項を残すかが効く」に直した。<br>・§5 の「The existence of the deleted word matters」<br>・序論の対応する箇所<br>・結論 |
| Q13 | 結論で、命題 6.1 の仮定（文脈が型のイデアルを強いる、初期の非終端記号が右辺に現れない）を明記した。 |
| Q05 | 未解決問題 9.2 を、最小値 $P_K(L)$、$P_C(L)$ と一様な多項式 $p$ で書き直した（十分条件ならば $P_C\le2p(P_K)^2$）。 |
| Q04 | 定理 4.6 に型付きの主張を加え、証明に相互包含の論証を書いた。仮定は $\cl_{\tau(A)}(K_A)=\cl_{\tau(A)}(\{g_A\})$、$g_A\in F_{\tau(A)}$。結論は文脈 $\D_B(g_A)$ による型付きの提示。 |
| Q07 | 序論の削除の族の段落に「for $n\ge2$」を入れた。 |
| Q01, G05 | Abstract を次のように直した。<br>・「admit untyped context presentations of product size polynomial」<br>・「copies of the terms prefixed by short tags」<br>・「a change of grammar can be necessary for a polynomial bound」 |
| Q02 | 序論の「Measures」に次の二点を書いた。<br>・総長は単位の費用で数える。<br>・$L_n,M_n,M^\sharp_n$ のアルファベットは固定だが、$V_n$ のアルファベットは $n$ とともに増える。 |
| Q03 | 旧命題 4.6 を、定理 4.6（主な閉包）の系 4.7 にした。一語の核なら短縮を $x$ によらずに選べること（CEH の Def. 24）は、系の後の注意に残した。 |
| Q06 | §4 の冒頭を直した。有限性は最小の木での反復を排除するために使い、逆向きの評価も同じように使う。 |
| Q10 | 関連研究に次の対比を入れた。成分を商として取り出す札は KY 2021 Thm. 5 にあり、新しいのは札付きの言語で核の下界が残ること。 |
| Q11 | Ogden–Ross–Winklmann (1985) を参考文献に加え、関連研究で mixing 補題の位置づけとして引用した。 |
| G01 | 序論を三群に分けた（A：一般の下界、B〜D：分離、逆向き）。逆向きは独立の段落「The reverse direction」にした。表 1 を作り直した。<br>・列：積の大きさ／全長<br>・行：$L_n$／$M_n$／$M^\sharp_n$（Theorem D を含む）<br>・上界と下界を記号で区別した。<br>表は、定理の始まりと重なる組版の不具合（クラスのページ出力の問題）を避けるため、「Finite observation」の前に置いた。 |
| G04 | 英語表現を直した。<br>・「Without the deletion there is no gap」→「Both kinds of presentation of $L_n$ admit constructions …」<br>・タグの文 → 「Apart from $R$, the only prefixes that violate …」<br>・「the author's positive-data reconstruction」→ 引用<br>・「Observers therefore never enlarge …」→「For fixed $r$ and $k$, typing does not enlarge the class identified by the primal learner」 |
| G08 | 序論で、学習器の成功は固定の $r,k$ のもとで極弱の性質により特徴づけられること（事実 2.3(b)）を明記した。 |
| G02, G03 | 図は入れていない。定理 4.6 の証明に、断片の節点を前もって固定し yield が互いに素であることと、$q$ の側は $G$ の最小の木を取り直すことを明記した。 |
| S8 の長さ | 序論を圧縮した。<br>・Formal verification を削除。<br>・関連研究・尺度・学習の段落を短くした。<br>・定理 C(ii) の第 2 文を表に移した。<br>結論は約半分に、注意 5.3 の後半は短くした。付録への移動はしていない。 |

## 変更していないもの

- 定理 A〜D、§4〜§8 の既存の結果の主張と証明（番号の付け替えを除く）。
- 計算機による検査のリンク：tools を commit `54c7556` に固定した（`check_two_marks.py` を含む）。

## 残り

- 新しい命題 6.3 と、書き直した Algorithm 3 の段落は、まだ外部の独立査読を受けていない。
- Lean の形式化（`KuriyamaMathlib`）はリポジトリに残っているが、論文では言及しない。命題 6.3 は Lean で形式化していない。
