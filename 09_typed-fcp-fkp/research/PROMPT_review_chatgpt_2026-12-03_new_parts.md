# 査読依頼：論文 09 の新しい二箇所の数学的検証

あなたは理論計算機科学（形式言語・文法推論）の査読者です。以下の論文のうち、**今回新しく書いた二箇所が数学的に正しいかどうかだけ**を、独立に厳密に検証してください。新規性・意義の評価、採点、書き方の提案は不要です。回答は日本語で、数式は LaTeX で書いてください。

## 対象（コミット固定）

- リポジトリ：https://github.com/growupkuriyama-hub/Papers
- コミット：`1e27dbb42bf5957b39d89bbdb5a96b20c8da7151`
- 本文：`09_typed-fcp-fkp/main.tex`（PDF は同じフォルダの `main.pdf`、31 頁）
  - https://github.com/growupkuriyama-hub/Papers/blob/1e27dbb42bf5957b39d89bbdb5a96b20c8da7151/09_typed-fcp-fkp/main.tex
- 題：*Context versus Kernel Presentations of Context-Free Languages: Succinctness Gaps and Finite Observation*
- 行番号はこのコミットの `main.tex` のもの、定理番号は PDF のもの。

リンクを開けない場合は、添付した `main.tex` または `main.pdf` を使ってください。

それ以外の結果は、複数回の査読を経ています。とくに次の結果は**前提として使ってかまいません**。

- 補題 2.6（node structure）
- 補題 3.5（Kernel Reduction Lemma）
- 補題 4.1、定理 4.3、系 4.4
- 命題 5.1
- 命題 6.1、注意 6.2
- 定理 6.8 とその後の注意

ただし、新しい箇所がそれらを**正しく引用しているか**（仮定が満たされているか、定数が合っているか）は検証対象です。

### 独立性のルール

自分の判定を `review.md` に書き終えるまで、同じフォルダの `research/` と `tools/` は**見ないでください**。書き終えたら `tools/check_two_marks.py` を読んで実行し、自分の検査と食い違う点があれば追記してください。

## 重点箇所 1：命題 6.3（at least two marks、`main.tex` 1158〜1194 行）

$L^{\ge2}_n$ は、$\Lce$ を二つ以上含む $L_n$ の語の全体です。命題は次の二つを主張しています。

- $n\ge3$ で、どの核の提示も（型なしでも任意の観測器で型付けしても）積 $\rho|N|\max(\kappa,1)\ge3\cdot2^n-n-10$ を満たし、全長が $2\sqrt{3\cdot2^n-n-10}$ 以上である。
- 注意 6.2 の $t$-型付きの文脈の提示は全長 $O(n^2)$ である。

次を確認してください。

1. $x=\Lfl\Lce\ta\Rce\Lce\ta\Rce\Rfl$、$x^\circ=\Lfl\Lce\ta\Rce\Lfl\ta\ta\Rfl\Rfl$、$T=x\Rfl^{n-2}$、$T^\circ=x^\circ\Rfl^{n-2}$ と、$w^*_n=R\,w^*_2\,\Rfl^{n-2}$ による $R$ の定義。$|R|=3\cdot2^n-n-10$ の計算。
2. 捕獲の条件 (4.1)：$\{R':R'T\in L^{\ge2}_n,\ R'T^\circ\notin L^{\ge2}_n\}=\{R\}$。とくに次の推論です。
   - $x$ の出現が $E_2$-節点であること（補題 2.6）。
   - 後続の $n-2$ 個の閉じ括弧がちょうどその祖先のものであり、祖先がすべて二項で、$\nu$ と根以外の祖先が右の子であること。
   - $y$ が祖先の開き括弧と左の子の yield からなること。
   - 「$yT^\circ\notin L^{\ge2}_n$ ⇔ $y$ が印を持たない」こと。
   - 印のない左の子が $w^*_j$ に限られ、$y=R$ となること。
3. 定理 4.3・系 4.4・補題 3.5 の適用。仮定（$L'$ の有限性、$R,T\ne\eps$ など）を満たしているか。$n=3$ を含めて定数が正しいか。
4. 上界：注意 6.2 の $t(w)=\min(\#_{\Lce}(w),2)$、$\mathsf I=\{2\}$ と命題 6.1 から、全長 $O(n^2)$ が出るか。$|\mathsf S^\sharp|=4$、各生成規則の非終端記号は 2 個以下、文脈長は $2n+1$ 以下、という数え方が正しいか。
5. 退化した場合：$n=2$ で $R$ が空になること。命題を $n\ge3$ に限っていることが適切か。

## 重点箇所 2：Algorithm 3 の段落（`main.tex` 1708〜1737 行付近、命題 7.6 の後）

引用元は M. Kanazawa, *Learning Context-Free Grammars from Positive Data and Membership Queries*, WoLLIC 2023（著者版 https://makotokanazawa.ws.hosei.ac.jp/publications/wollic2023.pdf 、§3.2、Algorithm 3、Theorems 7–8、性質 (d$^{\dagger\prime}$)）です。段落は三つの主張からなります。

1. **安定時の下界**：$r\ge2$、終端記号の塊の長さ $\ge1$、$\cap$ を含む任意の演算集合 $\Omega$ のもとで、次が成り立つか。Algorithm 3 が安定するなら、商 $L(G_n,E_{n-1})$ を持つ原子が非終端記号 $e$ になり、初期の原子から $\Lfl e\,e\Rfl$ への生成規則が検査で落ちるので、$w^*_{n-1}$ があるデータの因子になる。
2. **短い最初のデータ**：$\Omega$ が $\cap$、補集合、$\emptyset$、連接、文字 $\Lce$ を含むとき、次を確認してください。
   - $U=\overline{\emptyset}$ として、商 $\{c_i\}\Lc$ と $\{c_i\}\Lc\cap U\Lce U$ が $H_n$ の SPP を与え、演算が 8 個以下であること（演算の数え方の規約も）。
   - 原典の商の代表の順序（長さ辞書式、左の文脈が先）のもとで、最小の代表が一つの語 $d$ の文脈であること。ここで $\Lce$ が $\Lfl$ より前なら $d=u_n$、そうでなければ $d=b_n$（$b_0=\ta$、$b_{j+1}=\Lfl b_ju_j\Rfl$、$|b_n|=(n+1)^2$）。
   - $k\ge8$ で Theorem 8 を適用できること。
   - $n\ge5$ で、(d$^{\dagger\prime}$) が与える $D'\cup\{t\}\cup D''$ のどれかが長さ $3\cdot2^{n-1}-2>(n+1)^2$ 以上になること。量化の順序（入れ子の存在保証）に注意してください。
3. **拡張演算の必要性**：$\Omega$ がブール演算だけなら、成分は長さ $(n+1)^2$ 以下の文脈による商のブール結合になる。このとき、定理 6.8 の後の注意と $((n+1)^2+1)\cdot4(6n-4)<2^{n-2}$ により、$n\ge20$ で $H_n$ のそのような SPP はないか。不等式がすべての $n\ge20$ で成り立つかも確認してください。

## 判定の仕方

- 上の各小項目を **OK / GAP / FALSE** で判定してください。
  - **GAP**：主張は正しそうだが証明に穴がある。
  - **FALSE**：主張が偽、または反例がある。
- GAP と FALSE には、どの行のどの推論が問題か、局所的な修正案、修正後も主張が成り立つかの見通しを書いてください。
- 独立の有限計算を Python の標準ライブラリだけで行ってください。
  - 命題 6.3：$n=3,4$（できれば 5）で、例外の集合がちょうど $\{R\}$ であること、$|R|$ の値。
  - Algorithm 3：$n\le4$ で、二つの順序のそれぞれについて、各レベルの商の最小の代表が $d$ の文脈であること。

## 総合判定（三択）

- 「このまま投稿可」
- 「局所修正のみで投稿可」
- 「要再検討」（どちらかの箇所が偽、または修正に新しい論法が要る）

## 成果物

zip 一つにまとめて返してください。

- `review.md`：総合判定、小項目ごとの判定と根拠、`tools/check_two_marks.py` との突き合わせ（判定後に追記した部分は分かるように）
- `findings.csv`：列は `id,location,claim,verdict,severity,description,suggested_fix`。`severity` は `critical`、`major`、`minor`、`typo` のいずれかです。
- `checks/`：あなたの検査スクリプトとその出力
