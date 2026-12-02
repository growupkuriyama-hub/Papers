# 査読依頼：論文 09（IJFCS 投稿予定）の新しい結果の数学的検証

あなたは理論計算機科学（形式言語・文法推論）の査読者です。以下の論文のうち、**今回新しく加えた結果が数学的に正しいかどうかだけ**を、独立に厳密に検証してください。新しい結果の提案、改善案、意義や新規性の評価、採点は不要です。回答は日本語で、数式は LaTeX で書いてください。

## 対象（コミット固定）

- リポジトリ：https://github.com/growupkuriyama-hub/Papers
- コミット：`4407a92539f92013f08b9a298a6ba034adb7eb6b`
- 本文：`09_typed-fcp-fkp/main.tex`（PDF は同じフォルダの `main.pdf`、31 頁）
  - https://github.com/growupkuriyama-hub/Papers/blob/4407a92539f92013f08b9a298a6ba034adb7eb6b/09_typed-fcp-fkp/main.tex
- 題：*Context versus Kernel Presentations of Context-Free Languages: Succinctness Gaps and Finite Observation*

リンクを開けない場合は、添付した `main.tex` または `main.pdf` を使ってください。番号は PDF の番号に従います。

## 独立性のルール

自分の判定を `review.md` に書き終えるまで、同じフォルダの `research/` と `tools/` は**見ないでください**。`research/` には過去の査読、対応表、探索の記録があり、`tools/` には著者の検査スクリプトがあります。判定を書き終えたら次の 3 本を読み、自分の検査と食い違う点があれば追記してください。

- `tools/check_principal.py`
- `tools/check_split_family.py`
- `tools/check_tagged_family.py`

既存の結果（定理 A〜C、§4 の補題 4.1〜系 4.4、定理 4.5、命題 4.6、§5、§6 の定理 6.8 まで）は、既に複数回の査読と Lean 4 の形式化を経ています。これらは**前提として使ってかまいません**。ただし新しい結果が既存の結果を**正しく引用しているか**（仮定が満たされているか、定数が合っているか）は検証対象です。

## 重点箇所（今回新しい部分）

1. **定理 4.7**（short contexts for principal closures、p.13）
   - 命題 4.6 の $\mathcal D_B(t)$ と $B=2|N|\rho\max(\kappa,1)$ を一語の核から任意の有限の核に一般化し、$\mathcal D_B(t)^{\triangleleft}=\{t\}^{\triangleright\triangleleft}$ を主張しています。
   - 証明の置き換えの段階を確認してください。特に次の点です。
     - 置き換えた後の語 $p_0tq$ が $L$ に残る根拠（事実 2.3(a) で生成規則 $A\to e$ を加えた文法）が正しいか。
     - 置き換えの後も、残りの断片が「ある節点の yield で、もとの $L(G,A)$ に属する」と言えるか。
     - $p$ を覆う断片が $\rho|N|$ 個以下であること（定理 4.3 の証明の鎖の論法）が、木を取り替えた後も成り立つか。
     - $q$ の側を「同様に」処理するとき、$p'$ の長さの評価が壊れないか。
     - $p=\varepsilon$ の場合と $tq=\varepsilon$ の場合が正しく扱われているか。
   - 帰結（主閉包の SPP → 文脈長 $\le B$、積 $\le2(\rho|N|\max(\kappa,1))^2$）と、最後の文「$K_A^{\triangleright\triangleleft}$ が主閉包 $\iff$ $K_A^{\triangleright}=\mathcal D(g_A)$」、および型付きへの適用（補題 3.5）を確認してください。
2. **命題 4.8**（non-principal closures、p.13）。族 $V_n$、文法 $G^V_n$ です。
   - (a) の SPP の各成分の計算（$\{a_1,a_2\}^{\triangleright\triangleleft}=\{a_1,a_2\}$ など）と、$\rho=2$、$|N|=4n+7$、$\kappa=2$ を確認してください。
   - (b) 「$G^V_n$ と同じ文法のどの文脈の提示も $\ell\ge2^n$」の論証を確認してください。共通の文脈がちょうど 3 個であること、$\mathcal P_n\cap\mathcal Q_n=\{\mathtt a^{2^n}\}$、量化の順序が要点です。
   - (c) の文脈の提示（$|N|=4n+6$、$\ell=n+1$）が実際に SPP を与えるか、各成分の計算を確認してください。
   - 証明の後の段落の主張「$A$ と $C$ の成分は主閉包でない」を確認してください。
   - $n=1$ を含む小さい $n$ で破綻しないかも見てください。
3. **補題 6.9**（capture away from the left end、p.22）
   - 補題 4.1 の証明を「左の文脈が空でない節点」に限って使う部分、すなわち $peq_0$ が $R$ の最初の文字で始まるので $R$ に等しい、という論法を確認してください。
   - 左端から始まる断片を $\nu_0,\nu_1,\dots$ の鎖で分解して、被覆の個数が $2\rho|N|$ 以下になる論法を確認してください。$\nu_i$ の生成規則の右辺が終端記号で始まる場合や、空の yield を持つ子がある場合を含みます。
   - 全長の評価 $\max(q_1,q_2)+\max(\kappa,1)\ge\sqrt{2|R|}$ を確認してください。全長の定義 3.4 に照らして $\kappa$ の数え方が合っているかも見てください。
4. **定理 6.10**（an observer-free gap in total length、p.22）と、序論の**主定理 D**。族は $M^\sharp_n=M_n\cup\bigcup_{i=1}^n t_iL^\zeta_i\cup\{t'_iw^*_i:0\le i<n\}$ です。
   - (a) 次の点を確認してください。
     - 文脈 $(t_i,\varepsilon)$、$(t'_i,\varepsilon)$、$(\varepsilon,\varepsilon)$ が、強 1-文脈の提示（各非終端記号の成分が $L(G,A)$ にちょうど等しい）を与えるか。
     - $|N|=2n+1$、$\rho=n+3$、$\ell=n+2$ であるか。
     - 全長 $2n^2+42n-19$ の内訳（注意 5.3 の $28n-22$ の引用を含む）が合っているか。
     - タグの接頭辞性によって $\{(t_i,\varepsilon)\}^{\triangleleft}=L^\zeta_i$ と言えるか。
   - (b) 次の点を確認してください。
     - 補題 6.9 の仮定、すなわち $R'\ne R$ で $R'T\in M^\sharp_n$ かつ $R'T^\circ\notin M^\sharp_n$ となる $R'$ がすべて $\#$ で始まること。これは全場合（$M_n$ の語、$t_i$ 付き、$t'_i$ 付き）で成り立つ必要があります。
     - 「$T$ の文字 $\mathtt a$ は $n$ 対の括弧の中にあるので $i=n$」の根拠。
     - 下界の定数 $(3\cdot2^n-n-5)/2$ と $\sqrt{2(3\cdot2^n-n-5)}$。
   - 主定理 D の「積 $O(n^3)$」が (a) から従うかを確認してください。
5. **新しい結果についての周辺の記述**：次の記述が、上の定理の内容と食い違っていないか確認してください。
   - Abstract
   - 序論（p.3〜5 の定理 B の後の段落、「Tags in place of the observer」、Related work の新規性の文、「Formal verification」の段落）
   - 未解決問題 9.2（定理 4.7 への帰着の主張）
   - 結論の第一段落

## 判定の仕方

- 上の各主張（小項目ごと）を **OK / GAP / FALSE** で判定してください。
  - **GAP**：主張は正しそうだが証明に穴がある。
  - **FALSE**：主張が偽、または反例がある。
- GAP と FALSE には、どの行のどの推論が問題か、局所的な修正案（あれば）、修正後も主張が成り立つかの見通しを書いてください。
- 退化した場合に注意してください。$n=1,2$、空語、$\kappa=0$、核が一語、初期記号が右辺に現れる文法、$p=\varepsilon$ または $q=\varepsilon$、ある非終端記号の yield が空、などです。
- 独立の有限計算を行ってください。Python の標準ライブラリのみを使い、次の範囲を目安にします。
  - 命題 4.8：$n\le3$ で (a)(b)(c) の成分の計算。(b) は、文法 $G^V_n$ の SPP で短い文脈だけから成るものが存在しないことの確認。
  - 定理 6.10：$n\le3$（できれば 4）で次を確認してください。
    - (a) の各成分の等式と全長。
    - (b) の仮定、すなわち $R'$ の列挙。
  - 定理 4.7：ランダムな小さい有限言語と文法で $\mathcal D_B(t)^{\triangleleft}=\{t\}^{\triangleright\triangleleft}$ を検査。
- 数値の伝播を確認してください。本文中の定数が出てくるすべての場所（Abstract、序論、表、本文、結論）で一致しているかを表にします。対象は $2n^2+42n-19$、$(3\cdot2^n-n-5)/2$、$\sqrt{2(3\cdot2^n-n-5)}$、$2^n$、$n+1$、$4n+7$、$4n+6$、$2(\rho|N|\max(\kappa,1))^2$ です。

## 総合判定（三択）

- 「このまま投稿可」
- 「局所修正のみで投稿可」
- 「要再検討」（新しい結果のいずれかが偽、または修正に新しい論法が要る）

## 成果物

zip 一つにまとめて返してください。

- `review.md`：総合判定、重点箇所ごとの判定と根拠、数値の整合表、`tools/` との突き合わせ（判定後に追記した部分は分かるように）
- `findings.csv`：列は `id,location,claim,verdict,severity,description,suggested_fix`。`severity` は `critical`、`major`、`minor`、`typo` のいずれかです。
- `checks/`：あなたの検査スクリプトとその出力
