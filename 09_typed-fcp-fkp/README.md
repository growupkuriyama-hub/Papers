# 09 — Robust Evidence in Distributional Learning

**Complexity and Order Separations**. [English source](main.tex), [30-page PDF](main.pdf). Round 5 candidate for author verification and independent review; **not submitted**. Minimum robust evidence is NP-complete on an explicit family over a fixed six-letter alphabet even with unit weights; on marked length-two targets exact verification is polynomial at width one and coNP-complete at every fixed width of at least two (indexed, growing alphabets). At the same widths and on the same length-two regime, weighted minimum evidence is Sigma_2^P-complete, even with three strictly positive weight values. The new approximation comparison is 11/6 at marked width one versus second-level hardness within N^(1−ε) at every greater fixed width with binary weights (N is input bit length). The length-two reset-role search stores at most 4^|Sigma| states; a local certificate extends the width-one approximation to some targets without a global marker. Bounded homogeneity gives a finite activation basis for soundness. The previous matched-access and random-order separations remain central. [Checkpoint](research/dots_tcs/PROGRESS.md) · [Report](research/dots_tcs/REPORT.md) · [Assessment](research/dots_tcs/reviews/R5_FINAL_ASSESSMENT.md) · [Experiments](research/dots_tcs/experiments/).

The Japanese text is the legacy IJFCS version and is **not** synchronized. Historical English material remains in the [pinned 42-page draft](https://github.com/growupkuriyama-hub/Papers/blob/f63a87fe742f7d1dc552b4fabe6b93cb4884b63a/09_typed-fcp-fkp/main.tex). The notes below describe earlier manuscript states and do not describe the current English source/PDF.

---

# 09_typed-fcp-fkp — 有限観測と有限文脈・有限核性質

*Context versus Kernel Presentations of Context-Free Languages: Succinctness Gaps and Finite Observation*（IJFCS 向け、2026-12-01 に組み替え。旧題 *Frames versus Exemplars*、JoLLI 版は db41d9d）

- **2026-12-01 の組み替え**：[`research/IJFCS_RESTRUCTURE_2026-12-01.md`](research/IJFCS_RESTRUCTURE_2026-12-01.md)。日本語版は 2026-12-02 に IJFCS 版へ追随
- **本文に載せない内容**：[`archive/README.md`](archive/README.md)（2026-12-01 の圧縮で削った §8 の大半・付録、JoLLI 版の言語学的な枠組み、それ以前に外したもの、載せていない発見の一覧）

- 旧英語 IJFCS 版（履歴資料、現行の main.tex/PDF とは異なる）: IJFCS 版、ws-ijfcs クラス、26 頁、2026-12-03 の第 2 回の圧縮まで反映
- 日本語版（査読用の全訳、IJFCS 英語版と同じ版、27 頁、2026-12-02）：[`japanese/main_JP.tex`](japanese/main_JP.tex)（[PDF](japanese/main_JP.pdf)）。定理番号・ラベル・数式は英語版と一対一
- 研究報告（日本語、現行）：[`research/REPORT_2026-11-25.md`](research/REPORT_2026-11-25.md)。12 頁初稿時点の報告 [`research/REPORT_2026-11-24.md`](research/REPORT_2026-11-24.md) は履歴として残す
- 研究台帳（状態の分類・否定された案）：[`research/LEDGER.md`](research/LEDGER.md)
- 外部査読（ChatGPT、2026-11-24、major revision・反例なし）と対応：[`research/REVIEW_RESPONSE_2026-11-24.md`](research/REVIEW_RESPONSE_2026-11-24.md)、原本は [`research/external_review_2026-11-24/`](research/external_review_2026-11-24/)
- 2 回目の外部査読（ChatGPT／Astra、2026-11-25、major revision 相当・主定理の撤回なし）と対応：[`research/REVIEW_RESPONSE_2026-11-25.md`](research/REVIEW_RESPONSE_2026-11-25.md)、原本は [`research/external_review_2026-11-25_astra/`](research/external_review_2026-11-25_astra/)
- 3 回目の査読（Claude、#1 の Reviewer 1・2 の観点、2026-11-26、major revision・反例なし）と対応：[`research/REVIEW_RESPONSE_2026-11-26.md`](research/REVIEW_RESPONSE_2026-11-26.md)、原本は [`research/external_review_2026-11-26_tcs1_lens/`](research/external_review_2026-11-26_tcs1_lens/)
- 2026-11-27 の査読：ChatGPT の独立査読 2 回（`research/external_review_2026-11-27_chatgpt/`、`research/external_review_2026-11-27_chatgpt_r2/`）と対応 [`research/REVIEW_RESPONSE_2026-11-27.md`](research/REVIEW_RESPONSE_2026-11-27.md)、[`research/REVIEW_RESPONSE_2026-11-27_r2.md`](research/REVIEW_RESPONSE_2026-11-27_r2.md)
- 凍結版（`2cd1ece`）の独立検証査読（ChatGPT、2026-11-27、**局所修正のみで投稿可**・反例なし）と対応：[`research/REVIEW_RESPONSE_2026-11-28_frozen.md`](research/REVIEW_RESPONSE_2026-11-28_frozen.md)、原本と依頼文は [`research/external_review_2026-11-28_chatgpt_frozen/`](research/external_review_2026-11-28_chatgpt_frozen/)
- Astra の重点査読（2026-11-28、`61f8a16`、Minor Revision・主定理への反例なし、#1 の番号照合は一致）と対応：[`research/REVIEW_RESPONSE_2026-11-28_astra_focus.md`](research/REVIEW_RESPONSE_2026-11-28_astra_focus.md)、原本と依頼文は [`research/external_review_2026-11-28_astra_focus/`](research/external_review_2026-11-28_astra_focus/)
- 有限計算：`python3 -I tools/check_deletion_family.py 4`、`python3 -I tools/check_reduction_identity.py 4000`、`python3 -I tools/check_toy_example.py`、`python3 -I tools/check_exemplar_upper.py 4`、`python3 -I tools/check_rec_samples.py`、`python3 -I tools/check_untyped_frames.py 5`、`python3 -I tools/check_parity_typing.py 4`、`python3 -I tools/check_general_capture.py 4`、`python3 -I tools/check_ideal_restriction.py`、`python3 -I tools/check_frame_total_length.py 7`、`python3 -I tools/check_flat_example.py 3`、`python3 -I tools/check_untyped_two_frames.py 4`

**2026-11-26 追記：** Python のジェネレータ関数の例を序論「答え：指数的な隔たり」の冒頭に移して定理 A の動機づけにし、考察では文字どおりの移植についての留保だけを残した。中国語の疑問詞原位置の類例は削除。定理・証明に変更なし。

**2026-11-26 追記（2）：** 序論に段落「Positive data and membership queries」を追加した。#1 の学習モデルが正例のみであること、所属質問は文法性判断の要求にあたり、子どもの言語獲得では明示的な否定証拠が乏しいとされること（Marcus 1993、動機づけのみで獲得についての主張はしない）、観測器は正例だけの設定で働き、所属質問があれば $\mathcal C^{\rm cf}_s$ について不要になること（Gold 1967、注意 5.7）を一か所にまとめた。「固定型付けの理論との関係」の重複する一文は削除。参考文献に Gold (1967)、Marcus (1993) を追加。英語版 23 頁、日本語版 25 頁。定理・証明に変更なし。

**2026-11-26 追記（3）：** §2.1 のクラスの記法を定義と同じ順（強・弱・極弱）に並べ直し、$\mathrm{FCP}^k_{\rm st}\subseteq\mathrm{FCP}^k_{\rm w}\subseteq\mathrm{FCP}^k_{\rm vw}$（FKP も同様、核では後ろが等号、文脈では $k\ge2$ で真）とその理由を一文で添えた。英日とも。

**2026-11-26 追記（4）：** 2 回目の独立査読（Claude、#1 の Reviewer 1・2 の観点、第 2 版）を反映。注意 5.3 の問い（特性標本は因子 $w^*_{n-1}$ を含むか）は $n=3$ で否（11 語の反例、`tools/check_rec_samples.py`）と書き換え、問いを「長さ $2^{\Omega(n)}$ の語が要るか」に。定理 4.4 の後に、自明な列挙の提示も積は $O(n)$ 倍以内であること（尺度は規則数を数えない）と、下界の内容（$\rho|N|$ が多項式なら $\kappa$ は指数的）を追加。注意 5.7 を補題 5.1 と #1 の特性標本から導く形に。小節を番号なしに（補題・系・命題の番号との衝突解消）。付録の集合 $B$ を $\mathcal B$ に。系 6.2 の量化を明確化。Clark (FG 2009) を引用。英語版 23 頁、日本語版 26 頁。

**2026-11-27 追記：** 謝辞（金澤誠氏・吉仲亮氏）を英日とも削除した（著者の判断）。

**2026-11-27 追記（2）：構成の変更。** 題を「Frames versus Exemplars: An Exponential Gap for Syntactic Categories」に変更。定理 A を観測器なしの形に：型なしの枠の文法 $F_n$（新しい命題 4.3、非終端記号 $n+1$、$\rho=3n$、文脈長 $\le2n$、強 1-FCP、規則 $2^n+2n-2$）と見本の下界（どの観測器でも）と $H_n$ の見本の上界。観測器の結果は新しい定理 C（定理 6.6：標識の観測器は枠の文法の規則数を $6n-4$ に減らし、見本は助けない）と定理 B にまとめ、第 6 節の題を「The role of the observer」に。未解決問題 8.3 を「型なしの枠は指数個の規則を要するか」に書き換え。序論・Abstract・考察・結論を対応して改稿。検証：`python3 -I tools/check_untyped_frames.py 5`。英語版 24 頁、日本語版 27 頁。

**2026-11-27 追記（3）：全長の比較。** 定義 3.4 に提示の全長（生成規則と証人の長さの総和）を追加。定理 6.6(d)（序論の定理 C(iii)）：$s_U$ のもとで枠の提示の全長は $O(n^2)$、$M_n$ のどの見本の提示も（どの型付けでも型なしでも）全長 $(3\cdot2^{n-1}-1)^{1/3}$ 以上。観測器なしでは $F_n$ の全長 $\Theta(n2^n)$ と $H_n$ の見本の提示の $\Theta(2^n)$ は同程度であり、定理 A はパラメータの隔たり、定理 C(iii) は全長の隔たりと明記。未解決問題 8.3 を「型なしの枠の提示は全長 $2^{\Omega(n)}$ を要するか」に。`tools/check_untyped_frames.py` に全長の計算を追加。

**2026-11-27 追記（4）：** ChatGPT の独立査読（`research/external_review_2026-11-27_chatgpt/`、Major、主定理は正しい）に対応。表の注記の偽の一般化を修正し、長さの偶奇の例を注意 4.7 に追加。定理 6.6(d) の全長の下界を $2\sqrt{3\cdot2^{n-1}-1}$ に強化。全長での比較の過剰な推論、未解決問題 8.3 の解釈、「各パラメータが別々に指数的か」の誤記を修正。検証コードの型判定・全長の集計・終了コードを修正し、`tools/check_parity_typing.py` を追加。対応の記録は `research/REVIEW_RESPONSE_2026-11-27.md`。英語版 25 頁、日本語版 28 頁。

**2026-11-27 追記（5）：短縮。** 序論を約 5 頁から 3 頁に（三つの主定理の文はそのまま、周りの説明の重複を整理し、「固定型付けの理論との関係」を「既知のことと新しいこと」に統合）。§2・§3 の既知の補題の証明と例、使わない逆向きの段落、注意 3.6 を圧縮。§5 の導入と注意、考察、未解決問題の説明、結論、AI 利用の申告を圧縮。定理・証明の内容は変更なし。英語版 22 頁、日本語版 25 頁。

**2026-11-27 追記（6）：一般形。** 捕獲補題を一般形に（補題 4.4、条件 (4.1)）し、一語削除の補題 4.5、一般の核の下界（定理 4.6）を追加。$M_n$ では入れ替える接尾辞を最後の $E_1$-節点に選び直し、下界を $3\cdot2^n-n-5$ に改良（定理 4.7、旧 $3\cdot2^{n-1}-1$）、全長の下界も $2\sqrt{3\cdot2^n-n-5}$。§6 にイデアルによる制限（命題 6.6）とその二つの例（注意 6.7：$H_n$、標識が二つ以上）、一般の隔たり（定理 6.9）を追加。探索の記録は Project の `claude/claude_typed_fcp_fkp_explore_AB_2026-11-27.md`。検証：`check_general_capture.py 4`、`check_ideal_restriction.py`。英語版 24 頁、日本語版 27 頁。

**2026-11-27 追記（7）：観測器なしの枠の全長（旧未解決問題 8.3 の解決）。** 観測器なし、または $\lceil a\rceil$ と $\lfloor aa\rfloor$ に同じ型を与える観測器のもとでは、$M_n$ のどの枠の提示も $(\ell+1)\sum|\alpha|\ge2^{n-2}$ を満たし、全長 $2^{n/2}$ 以上（定理 6.12）。一般の $j$ では $(3\cdot2^{j-1}-1)(\ell+1)\sum|\alpha|\ge2^{n-j}$（長さの偶奇の観測器でも $2^{n/2}/\sqrt5$ 以上）。旧命題 8.4 を型付きに拡張して補題 6.10 に移し、混合の補題 6.11 を追加。定理 C に (iv)、定理 6.8 に (e) を追加し、全長での比較は「観測器がなければ枠も見本も指数、標識の観測器で枠だけ $O(n^2)$」に。未解決問題 8.3 は指数の値と一般形を問うものに置き換え。探索の記録は Project の `claude/claude_typed_fcp_fkp_explore_C_2026-11-27.md`。検証：`check_frame_total_length.py 7`。英語版 25 頁、日本語版 28 頁。

**2026-11-27 追記（8）：AI 利用の申告を最小限に。** TCS #1（TCS-D-26-00494 R1）と同じ文面（言語の編集・原稿の構成・数学的議論の検討の補助として ChatGPT と Claude を使用、著者が検討・編集し結果と証明に全責任を負う）に置き換え。詳細は査読で問われたときに答える方針。 Data availability も TCS #1 と同じ一文（No empirical data were used…）にし、本文の `tools/check_rec_samples.py` の名指しを「計算機で発見した」に。`tools/` は引き続きこのリポジトリにあり、求められたら示す。

**2026-11-27 追記（9）：ChatGPT の独立査読・第2回への対応。** 査読は `research/external_review_2026-11-27_chatgpt_r2/`（Editor Major / R1 Minor / R2 Major、総合 8.0）、対応は `research/REVIEW_RESPONSE_2026-11-27_r2.md`。命題 6.6 の誤り（イデアル外の旧初期記号のコピーが残る）を修正し、定理 4.6・6.9 の空の場合、注意 6.7、定理 6.12 の細部を補った。Abstract を 243 語に短縮し、一般性・単調性・最適性の主張を限定。木構造を持たない平らな族を例 6.13 として追加。検証：`check_flat_example.py 3`（新規）、`check_ideal_restriction.py`（回帰検査を追加）、`check_exemplar_upper.py`・`check_toy_example.py` を修正。英語版 26 頁、日本語版 28 頁。

**2026-11-27 追記（10）：24 頁に短縮、平らな族の文献調査。** 重複を削った（序論の「正例と所属質問」と「学習への応用」を統合、「構成」の段落を削除、定理 A・C の後の比較、§6 の比較の段落、§7 の考察、結論、注意 3.6・5.3・5.6・5.7・5.8・6.7、系 6.2 の後の一文、Python の例のコード片など）。証明は削っていない。付録の表を一段小さい字に。英語版 24 頁、日本語版 27 頁。平らな族とその大きさの比較は、見つかった文献にはなかった（部品の倍化文法は標準）：`research/LITERATURE_flat_family_2026-11-27.md`。

**2026-11-27 追記（11）：先行研究 4 本を本文で確認、引用を追加。** Kanazawa–Yoshinaka 2021、Yoshinaka 2011・2012、Baumann ほか 2022 を読んだ（記録は `research/LITERATURE_flat_family_2026-11-27.md`）。どれも枠と見本の提示の大きさを比べておらず、新規性は保たれる。「What is known」に比較は定性的であるという一文、定理 6.12 の後に KY2021 の負の文脈の成分への拡張、例 6.13 にタグが KY2021 の $\#d^i$ にならうことを追加し、ky2021・yoshinaka2012lata を引用。頁数を保つため参考文献の DOI の URL を外し、付録 A の表をフロート（表 1）にした。英語版 24 頁、日本語版 27 頁。

**2026-11-27 追記（12）：凍結版の独立検証査読への対応。** `2cd1ece` を凍結し、ChatGPT に新しい会話で今日追加した部分（命題 4.3〜定理 4.8、命題 6.6〜例 6.13、Abstract・結論）を、過去の査読を見ずに検証させた。判定は「局所修正のみで投稿可」。主定理 A・C と新しい補題・定理に反例も閉じていない証明の穴もなく、R2-01〜R2-18 は見送り分を除き修正済みと確認された。指摘 F01〜F05（文面または局所的な理由づけ）を英日とも修正した：定理 6.9 から直接出る部分の限定（F01）、尺度と観測器の条件の明記（F02、Abstract の「標識を見る観測器」を「$\lceil a\rceil$ と $\lfloor aa\rfloor$ を分ける観測器」に）、Limits の仮定を捕獲の条件 (4.1) に（F03）、結論で双対学習器の下界を別の論法と明記（F04）、注意 5.7 の「閉包は変わらない」を「文脈集合は変わらない」に（F05）。頁数を保つため、定理 6.8 の後の全長の比較の繰り返しを削った。定理・証明・数値の変更なし。英語版 24 頁、日本語版 27 頁。記録：`research/REVIEW_RESPONSE_2026-11-28_frozen.md`。

**2026-11-27 追記（13）：冗長な箇所の洗い出し。** `3a0a893` の英語版を通読し、重複（A1〜A10）、本筋から外れる部分（B1〜B10）、圧縮できる証明・既知の部分（C1〜C5）、構成の選択（D1〜D3）を一覧にした：`research/REDUNDANCY_AUDIT_2026-11-27.md`。原稿は未変更。§4 冒頭に F03 と同じずれが残っていることも見つけた（A10）。

**2026-11-27 追記（14）：重複の削除と圧縮（A1〜A10、C1〜C3）。** 洗い出しの A と C を英日とも反映した。定理 A の再掲だった定理 4.8 を削除し、定理 6.8 を全長の命題 6.8 に縮め、比較の文と注意 5.6 の表を序論の表 1 一つに集約、型付きの但し書きを補題 3.7 の後の一文に、§7 の重複した二段落を削除、学習器の説明と命題 3.5・6.3 の証明を圧縮。§4 冒頭の F03 の直し残しも修正。定理・証明の内容の変更なし。英語版 24 頁（最終頁は 4 行）、日本語版 26 頁。§4 以降の番号が一つずつずれた（例：注意 4.9 → 4.8）。記録：`research/REDUNDANCY_AUDIT_2026-11-27.md` の「反映の記録」。

**2026-11-27 追記（15）：本筋から外れる部分の削除（B1〜B9）。** Python の例（序論・$s_U$ の説明・§7、参考文献）、注意 3.6（EXREG）、注意 5.8 を削除し、注意 5.7 を 6 行に、注意 4.8 の偶奇の例と系 6.2 をそれぞれ一文に、定理 6.12 の後の KY2021 への拡張と注意 5.3 の計算機の発見を削除、未解決問題 8.4 を強 FKP の一問に絞った。B10（§2 の SPP の例）は残した。§7 は「Limits」に。定理・証明の変更なし。英語版 23 頁、日本語版 25 頁。§3・§5・§6 の番号がずれた。記録：`research/REDUNDANCY_AUDIT_2026-11-27.md` の「B の反映の記録」。

**2026-11-27 追記（16）：構成の選択（D）。** D3 だけ採り、「Limits」の節を結論の第二段落に移した（§7 未解決問題、§8 結論）。D1（命題 6.4 の証明を概略にして付録を削る）と D2（型付き学習器を落とす）は、新しい結果の検証可能性と、観測器と学習の話のつながりを失うので採らない。理由は `research/REDUNDANCY_AUDIT_2026-11-27.md` の「D の判断」。英語版 23 頁、日本語版 25 頁。

**2026-11-27 追記（17）：Astra の徹底査読への対応。** `bfee14b` を Astra が S1〜S8 の区切りで通読し、区切りごとに push した（`research/external_review_2026-11-27_astra_full/`）。判定は Minor Revision、総合 8/10（Editor・R1・R2 とも Minor）。主定理 A〜C に反例なし。指摘 10 件（FALSE 2：序論の「at least」の欠落と結論の一語削除の条件、GAP 3：命題 3.5 の証明、表 1 の学習器の仮定、序論の左文脈の向き、ほか minor・typo）を英日とも修正した。うち 3 件（A01・A05・A09）は同日の Claude の圧縮・修正が持ち込んだもの。定理・証明の内容の変更なし。英語版 23 頁、日本語版 25 頁。記録：`research/REVIEW_RESPONSE_2026-11-27_astra_full.md`。

**2026-11-27 追記（18）：言語学的な意義付け。** 「$M_n$ が人工的に見える」という弱点に対し、序論に二つの段落を加えた。(1) 枠と見本を、構造主義の試験枠（Fries 1952）と事例基盤・用例基盤モデル（Bod 2006、Bybee 2006）の二つの伝統に対応させた。(2) $M_n$ を「少なくとも一つ」の条件として位置づけた：音韻論の義務性（Hyman 2006）と厳格層仮説（Selkirk 1984、Nespor & Vogel 1986）、標準日本語の主格要件（Kishimoto 2010、多重主格は Kuno 1973）。葉の記号が一種類で深さが一様なら標識のない構造はちょうど一つなので、一語の削除は認可条件そのものである。結論に、類比は例示であること、頂点性と組にした「ちょうど一つ」は扱わないことを加えた。定理・証明の変更なし。英語版 23 頁、日本語版 25 頁。記録：`research/LINGUISTIC_MOTIVATION_2026-11-27.md`。

**2026-11-28 追記：Astra の重点査読への対応。** Claude が依頼文を書き、Astra が `61f8a16` の気になる箇所（前回の指摘への修正、言語学の段落と典拠、Abstract・序論・結論の主張、§6 後半の証明、新規性、#1 の番号照合、模擬査読）を S0〜S8 で確認した（`research/external_review_2026-11-28_astra_focus/`）。判定は Minor Revision、主定理への反例なし、#1 の番号は arXiv v5 と 13 か所すべて一致。指摘 12 件を英日とも反映した：定理 6.11 の因子 $\ell+1$ は除けないこと（型なしの $H_n$ に枠を二つずつ与えると $\sum|\alpha|=O(n)$）を定理の後に示して未解決問題 7.3 の副問を削除（B10、`tools/check_untyped_two_frames.py 4`）、序論の「Exemplars cannot」の誤り（B05）、イデアル制限と捕獲の説明の仮定（B01・B06）、Clark (ICGI 2016) の引用（B08）、ほか minor。B09 は著者稿を読んでから反映し、命題 5.5 の後に Kanazawa (WoLLIC 2023) との関係を一文で追加した（`research/LITERATURE_kanazawa2023_wollic_2026-11-28.md`）。定理・証明の変更なし。英語版 23 頁、日本語版 26 頁。記録：`research/REVIEW_RESPONSE_2026-11-28_astra_focus.md`。

**2026-11-28 追記（2）：Kanazawa (WoLLIC 2023) の Algorithm 3。** 著者稿の全文を読み、命題 5.5 の論法が Algorithm 3 にそのまま通ること（$M_n$ に収束するまでに $w^*_{n-1}$ を含むデータが必ず要る）、拡張正則の演算のもとでは $M_n$ が短い原子だけの小さな文法を持つことを確かめた（`research/KANAZAWA2023_ALG3_ON_Mn_2026-11-28.md`）。ChatGPT の独立検証（`research/external_review_2026-11-28_chatgpt_alg3/`）は「局所的な修正で正しい」：原子の正規化（K01）、長い例の場所（K04）、尺度（K05）を直して、命題 5.5 の直後の文を書き換えた（英日とも）。結論：Kanazawa の性質 (d†′) は追加の例の個数を抑えるが、その長さまで目標の文法の大きさの多項式で抑えることはできない。英語版 23 頁、日本語版 26 頁。

**2026-11-28 追記（3）：ブール演算の場合。** ChatGPT が検証の中で示した「成分が商のブール結合の SPP でも $2(\ell+1)\sum|\alpha|\ge2^{n-1}$」を Claude が確認した。定理 6.11 の証明で枠を使うのは補題 6.9 の一か所だけで、区別する文脈が区別する原子に置き換わるだけで通る（向きは補題 4.1 で一つに決まる）。拡張正則の演算では通らない。短い原子と小さな文法を両立させるのは正則演算で、Algorithm 3 のデータの長さの下界は演算の選び方によらない。記録は `research/KANAZAWA2023_ALG3_ON_Mn_2026-11-28.md`。定理 6.11 の後の「因子 $\ell+1$ は除けない」段落の末尾に一文として反映した（英日とも。23 頁を保つため参考文献を 4 件略記）。

**2026-11-28 追記（4）：尺度の整理。** 仕上げ前の洗い出し（`research/FINAL_AUDIT_2026-11-28.md`）の A4・B1・B3 を英日とも反映した。Abstract と序論で、定理 A は非終端記号の数・右辺と証人の長さの積の隔たり（$F_n$ の生成規則は指数個と明記）、尺度によらない全長での隔たりは標識の観測器のもとの定理 C、と書き分けた。Algorithm 3 の文に $k\ge8$ を追加。英語版 23 頁、日本語版 26 頁。

**2026-11-28 追記（5）：言語学の典拠の原著照合。** Fries (pp.74–75)、Selkirk (p.26)、Nespor & Vogel (p.7、第 2 版)、Kuno (第 3 章) は本文の主張どおり。Bod は「カテゴリーを事例で表す」とは言っていないので、「事例基盤のモデルは蓄えた事例で働き (Bod)、用例基盤のモデルはそこからカテゴリーが生じるとする (Bybee)」に直し、頁を明記した（英日とも）。記録：`research/LINGUISTIC_SOURCES_CHECK_2026-11-28.md`。英語版 23 頁、日本語版 26 頁。

**2026-11-28 追記（6）：今日の差分の独立な査読。** ChatGPT に `61f8a16..5cdba4f` の英語版の差分だけを読ませた（`research/external_review_2026-11-28_chatgpt_diff/`）。判定は「局所的な修正で投稿してよい」。指摘 16 件のうち、C04（定理 A は生成規則を数えないという文と定理 A(i) の矛盾）、C06（観測器の必要性の言い過ぎ）、C09（(d†′) についての結論の範囲）、C11（注意 5.6 の圧縮で落とした根拠）、C13（ICGI 2018 を 2019 と誤記）は今日の編集で入った誤り。C16 以外を英日とも反映した。記録：`research/REVIEW_RESPONSE_2026-11-28_chatgpt_diff.md`。英語版 24 頁、日本語版 26 頁、Abstract 246 語。

**2026-11-28 追記（7）：Abstract を JoLLI の読者向けに推敲。** 問い（一つの言語の二種類の提示の大きさ）を先に出し、$M_n$ を「抽象的な認可の条件」として一文で導入、二つの尺度（非終端記号の数・右辺と証人の長さ／全長）を「Measured by …」「In total length …」で書き分け、記号 $\lceil a\rceil$・$\lfloor aa\rfloor$ を「標識を持つ葉と標識のない葉の対」と言葉に置き換えた。主張の範囲は ChatGPT の C01・C02 の修正どおり（下界は $O(n)$ 倍で最良、一般化は適当な一語の削除）。248 語（数式を除くと 245）。英日とも。

**2026-11-28 追記（8）：最終修正の査読。** ChatGPT に `5cdba4f..0f10a5e`（前回の指摘への修正と書き直した Abstract）を読ませた（`research/external_review_2026-11-28_chatgpt_final/`）。判定は「局所的な修正で投稿してよい」、FALSE・OVERCLAIM なし。前回の指摘は大半が closed。新しい指摘 F01〜F12（Abstract の範囲の明示、「Hence」の因果、§5 の Algorithm 3 の段階の明示、記法など）を英日とも反映した。ChatGPT の Abstract の全面差し替え案は読みやすさのため採らず、指摘だけを取り込んだ。Abstract 246 語（ハイフン区切りで 249）。記録：`research/REVIEW_RESPONSE_2026-11-28_chatgpt_final.md`。

**2026-11-29 追記：Lean 形式化の第 1 回コメント。** `fd3fe3e` を対象に、原稿の変更を要する箇所はなし（`research/lean_review_2026-11-29/`）。証明の境界を明示する補足を英日とも入れた：捕獲補題は有限性を使わない（C02）、定理 4.6 の鎖節点と断片の数え方（C03）、定理 6.8 で空でない核があること（C04）、型付きの主学習器の非終端記号の数（C05）、有限言語が弱 1-FCP の単調性の反例にならない理由（C08）。記録：`research/REVIEW_RESPONSE_2026-11-29_lean.md`。英語版 24 頁、日本語版 26 頁。

**2026-11-29 追記（2）：命題 6.2 のポンプの形。** Lean 形式化の記録（`KuriyamaMathlib/ROADMAP.md` の phase 17〜18）で、命題 6.2（観測は文脈を助ける）の否定側の形式化が、原稿では一言だった $E\Rightarrow^+a^iEb^{2i}$（$i >0$）の取り出しに議論を要したため、証明に補足した（C09）：節点数が最小の導出木で $uv\ne\eps$、$c$ の位置の場合分け、$t=2$ の指数の比較で $j=2i$。主張・証明の筋は変更なし。記録：`research/REVIEW_RESPONSE_2026-11-29_lean.md` の追補。英語版 24 頁。

**2026-11-29 追記（3）：主学習器のデータ下界を強化。** 系 `cor:primal-data` の生成規則の端末ブロックは KY2017 Algorithm 2 の組の定義により一つのデータの語に順に重ならずに現れるので，$d=\|D_i\|$ として $\rho\le d+r$ と評価できる．従って $(d+r)d^{2k+1}\ge3\cdot2^n-n-5$，明示下界の分母は $2r+1$ から $r+1$ に改善される．英日本文・比較表を更新．Lean の `primal_convergence_sharp_bound` は CI #191 で検証済み（関係モデルの安定性を仮定；明示形への最後の代数計算は原稿で証明）．記録：[`research/REVIEW_RESPONSE_2026-11-29_primal_sharp.md`](research/REVIEW_RESPONSE_2026-11-29_primal_sharp.md)．PR #187 で main にマージ．英語版を再ビルドし 24 頁を確認（`main.pdf` 更新）．日本語版 PDF は未更新（CI でビルドは通るが，リポジトリの `japanese/main_JP.pdf` は旧版のまま）．

**2026-11-29 追記（4）：頂点性（ちょうど 1 つの印）。** PR #188 で main にマージ（`012a8ba`）。印がちょうど 1 つの言語 $L^1_n$ では隔たりが消えることを示し、命題 4.9（`prop:culminative`）として §4 末尾に追加した：見本は $\kappa\ge3\cdot2^{n-1}$（どの観測器でも）、枠は $\rho+\ell\ge3\cdot2^{n-1}$（型なし、またはファイバーが無限の観測器）。文法 $J_n$（$2n$ 非終端記号、$\rho=4$）が両方を達成し、$\kappa$ は下界に一致。主格の要求（複数可）と主強勢（ちょうど 1 つ）の対比。序論と結論に 1 文ずつ。小さな n の数値表は、証明済みの下界が小さな n では弱いため原稿には入れず記録のみ。検証：`tools/check_culminative.py`（n≤7、文脈の剛性は n≤4）、`tools/table_small_n.py`。記録：`research/CULMINATIVE_2026-11-29.md`。英語版 24 頁。

**2026-11-30 追記：一語の核に対する短い枠（R1+、命題 4.10）。** 逆向きの隔たりの探索（`research/REVERSE_GAP_EXPLORATION_2026-11-30.md`）から、ChatGPT の独立査読（`research/external_review_2026-11-30_chatgpt_R1/`）が提案した強い形 R1+ を収録した：有限言語 $L$ の SPP $(\{k_A\}\RL)_A$（$|k_A|\le\kappa$）について、$B=2|N|\rho\max(\kappa,1)$ 以下の長さの文脈だけで $\D_B(t)\Lc=\{t\}\RL$ がすべての語 $t$ で成り立つ。したがって $C_A=\D_B(k_A)$ が同じ SPP の枠の提示を与え、$\rho|N|\ell\le2(\rho|N|\max(\kappa,1))^2$。証明は最小の導出木での接頭辞・接尾辞の圧縮（非巡回の仮定は不要）、型付きは補題 3.6 で帰着。一語の核の範囲では隔たりは枠が勝つ向きにしか起こらない。無限言語では偽（KY2017 Prop. 2）。核が 2 語以上は未解決問題 7.4（`op:reverse`）。序論と結論に 1 文ずつ。英日とも。24 頁に収めるため、序論の学習の段落（詳細は表 1 に）と一般形の段落、結論の捕獲条件の再掲、命題 6.4 の後の重複した一文、注意 5.3・5.6 の括弧書きなどを詰め、参考文献を一段小さい字にした。定理・証明の内容の変更なし。検証：`tools/check_short_frames_exact.py`。記録：`research/REVIEW_RESPONSE_2026-11-30_R1.md`。英語版 24 頁（最終頁は参考文献のみ）。日本語版 PDF は未更新。

**2026-11-30 追記（2）：PDF の自動ビルド。** `.github/workflows/publish-09-pdfs.yml` を追加した。main への push で `main.tex` または `japanese/main_JP.tex` が変わると、英語版（pdfLaTeX）と日本語版（LuaLaTeX）を GitHub Actions でビルドし、`main.pdf` と `japanese/main_JP.pdf` を main にコミットする（固定 URL）。毎日 03:37 JST に古い PDF がないかも確認し、手動実行（workflow_dispatch）もできる。以後、PDF は手元でコミットしなくてよい。

**2026-11-30 追記（3）：Clark–Eyraud–Habrard (2010) を引用。** JMLR 11 の論文（著者提供の PDF）を確認し、英日とも 2 か所に引用を加えた。(1) 命題 4.10 の後：置き換えられる産出に要るのは $\D(k_\tau)\subseteq\D(z)$ だけで、これは同論文 Def. 24 の有限核性が求める包含を、非終端記号ごとに核の語一つで満たすものである（Def. 24 は加えて $N\Rightarrow^*k$ と CNF・終端規則の条件を課すので「同じ」とは書いていない。同論文の Lemma 25 の証明も、部分導出を核の語に置き換える同種の議論）。(2) 序論「What is known」：最小の核が DFA の状態数について指数的になりうるという同論文 Sec. 7.2 の注意。指数的な核そのものは既知であり、本稿の新しさは同じ言語の二つの提示の比較にあることをはっきりさせた。新規性の限定（"as far as we could check"）は既に入っている。英語版 24 頁。記録：`research/REVIEW_RESPONSE_2026-11-30_R1.md`。

**2026-11-30 追記（4）：命題 4.9・4.10 と圧縮箇所の独立査読への対応。** ChatGPT に `6dff739` を読ませた（`research/external_review_2026-11-30_chatgpt_P410/`）。判定は「修正が必要」だが、命題 4.9・4.10 への反例はなし。最も重い指摘：未解決問題 7.4 の枠の尺度 $\rho|N|\ell$ は列挙の文法と文脈 $(\eps,\eps)$ で 0 に退化する。枠の大きさを $\rho|N|\max(\ell,1)$ に正規化し（未解決問題 7.4、命題 4.10、表 1）、7.4 の「一語の核では肯定」を「見本の提示を一語の核に限れば肯定」に。ほかに命題 4.9・4.10 の証明の補足（端の場合、木の取り直し、ファイバーが無限の使いどころ、括弧の議論）、序論・結論の型と有限性の条件、段落 Learning の双対学習器の条件、一般形の段落の $RT^\circ\in L$ と補題 4.5、注意 5.6 の直接の論法、CEH2010 の文を包含に限定、KY2017 Prop. 2(i)。英日とも。英語版 24 頁。記録：`research/REVIEW_RESPONSE_2026-11-30_P410.md`。

**2026-11-30 追記（5）：Astra の全体査読への対応。** Astra が `c906c51` を S0〜S12 で通読査読した（`research/external_review_2026-11-30_astra_full/`）。判定は「局所修正のみで投稿可」、主定理と命題 4.9・4.10 に反例なし。FALSE 1 件（命題 3.5 の証明で、一つの学習器が $\mathcal E$ と $J$ の両方で全体を尽くすとした文。学習器ごとに分けた）、GAP 1 件（Kanazawa の Algorithm 3 の段落に、正規化した原子が長さ $(n+1)^2$ 以下の一語に現れる理由を追加）、OVERCLAIM 2 件（先行比較を「定性的」としたこと、交差依存の扱い）、MISCITED 1 件（FCP・FKP の等式は KY2017 の strong 版）などを英日とも修正。英語版 24 頁。記録：`research/REVIEW_RESPONSE_2026-11-30_astra_full.md`。

**2026-11-30 追記（6）：参考文献の字の大きさを元に戻した。** 著者の判断で、11-30 に 24 頁に収めるため入れた参考文献の `\small` を外し、本文と同じ大きさにした。英語版は 25 頁（最終頁は参考文献の末尾 9 行）。本文の変更なし。

**2026-11-30 追記（7）：結論の反復を整理。** (1) 「扱わない」が続いた最後の二文（交差依存など、範疇文法）を一文に。(2) 観測器の細分化の文（Abstract の最後の文と定理 B の繰り返し）を「How refining the observer acts depends on the property (Theorem B)」に。(3) 標識がちょうど一つの場合と一語の核の場合の二文を、序論 l.201–204 の言い回しの繰り返しから、結論としての言い方に（一つなら最短の語が指数的に長く型なしの隔たりは消える、$M_n$ の短い枠は複数の標識に頼る、逆向きには有限言語の枠は一語の見本の二乗の二倍以下）。日本語版では、序論と重なる補題 4.5 の条件の説明文も削った。数学の変更なし。英語版 25 頁。

**2026-12-01 追記（8）：Lean 検証の完了。** 本文の番号の付いた主張は、引用した外部の結果（事実 2.3）を除いてすべて Lean で機械検証済みになった（ブランチ `kuriyama-mathlib/bootstrap` の `3b9d5c0`、CI 46482546241 成功、`sorry` なし、標準の 3 公理のみ）。Lean の主張と原稿の文面を仮定まで照合し、原稿より弱いことしか示されていない箇所はなかった（学習器の実行モデル、系 5.4 の根の形、Algorithm 3 の外部定理への依存などの注記つき）：`research/LEAN_STATEMENT_AUDIT_2026-12-01.md`。

**2026-12-01 追記（9）：Lean 検証と AI 利用を原稿に反映。** (1) 序論の最後に段落「Formal verification」：事実 2.3 を除く番号付きの結果がすべて Lean 4 で検査済みであること、§5 の学習器は仮説が安定する実行として形式化したこと、Kanazawa の Algorithm 3 の注意は彼の同定の定理を前提とすること。(2) 申告の「Data availability」を「Data and code availability」にし、Lean の形式化（`kuriyama-mathlib/bootstrap` の `3b9d5c0`）と検算スクリプト（main の `f6d8652` の `tools/`）へのコミット固定のリンクを掲載（`xurl` で URL を改行可能に）。(3) 生成 AI の申告を実態に合わせて変更（著者の指示）：Claude が多くの証明と本文を起草し検算スクリプトを書いたこと、ChatGPT ほかが独立に査読したこと、Lean の形式化が AI の補助で作られたこと、著者が研究を主導し査読と形式検証を通じて結果を確かめ全責任を負うこと。(4) 系 5.4 に「Let $n\ge2$」。(5) Algorithm 3 の段落の結論を Lean の主張どおり「$n\ge5$ で、追加の例に長さ $3\cdot2^{n-1}-2$ 以上の語が含まれる」に。英日とも。英語版 25 頁。

**2026-12-02 追記：新規性を上げる探索と §4 の組み直し（段階 1）。** IJFCS 版の新規性を上げるため、片側性（核表示から多項式の文脈表示）と札付き族を探索した（Claude、記録は `research/ONE_SIDEDNESS_2026-12-02*.md` の 5 本と `research/TAGGED_GAP_2026-12-02.md`）。§4 の末尾に二つを追加：定理 4.7（主な閉包：核の閉包が 1 語の閉包なら、$k$ によらず、文法も SPP も保ったまま長さ $\le2\rho|N|\max(\kappa,1)$ の文脈で足りる。形式化済みの命題 4.6 の一般化）と命題 4.8（2 語の核で積 $O(n)$ の族 $V_n$（追記 (4) で $J_n$ から改名）：同じ文法ではどの文脈表示も $\ell\ge2^n$、兄弟を生成規則に埋め込んだ別の文法では $\ell=n+1$）。未解決問題 9.2 を、主な成分を持つ SPP への組み替えへの帰着つきに書き換え、序論の逆向きの文も対応。新しい二つは未形式化なので、Abstract と「Formal verification」の段落の記述を事実に合わせた。既存の番号は変わらない。英語版 30 頁（PDF は CI で更新）。日本語版は未追随。検証：`check_split_family.py 3`、`check_principal.py 1000 1`、ほかに探索用の `check_sibling_replacement.py`、`check_fixed_point_gs.py`、`check_sweep.py`、`check_tagged_family.py 4`。

**2026-12-02 追記（2）：札付き族と序論の組み替え（段階 2）。** §6 の末尾に小節「Tags in place of the observer」を追加：補題 6.9（左端を除く捕獲：捕獲の条件を破る語がすべて別の文字で始まるなら、核の積 $\ge|R|/2$、全長 $\ge\sqrt{2|R|}$）と定理 6.10（$M^\sharp_n=M_n\cup\bigcup t_iL^\zeta_i\cup\{t'_iw^*_i\}$：型なしの強 1-文脈の提示で全長 $2n^2+42n-19$、積 $O(n^3)$、どの核の提示も積 $\ge(3\cdot2^n-n-5)/2$、全長 $\ge\sqrt{2(3\cdot2^n-n-5)}$）。序論に定理 D（観測器なしで両方の尺度の隔たり）を追加し、Abstract を書き直した（193 語。札付き族と主な閉包の結果を入れ、形式化は「Most numbered results」に。未形式化の 6 件は序論の「Formal verification」に列挙）。構成・§6 冒頭・結論の第一段落を対応。既存の番号は変わらない。英語版 31 頁。検証：`check_tagged_family.py 4`。日本語版は未追随。

**2026-12-02 追記（3）：読みやすさの修正（段階 3、英語版）。** (1) 項の記号を変更：二項の結合 $\lfloor xy\rfloor$ → タイプライタ体の $[xy]$、印 $\lceil x\rceil$ → $\langle x\rangle$（床・天井関数と読まれるのを避け、文脈の対 $(u,v)$ の丸括弧とも区別）。マクロ \\Lfl 等の定義だけの変更。(2) 序論の「Refining the observer」を 6 行に（細分の定義は §3 の型付けの導入へ移動、クラスの記法の重複を削除）。(3) 「Formal verification」を整理（未形式化は引用の事実、算術の注意・系、今回の新しい 4 件と明記）。(4) 関連研究の新規性の文に札付き族と逆向きの結果を追加。(5) Kanazawa の Algorithm 3 の段落を約半分に（主張は同じ）。英語版 31 頁。

**2026-12-02 追記（4）：記号の衝突の解消と日本語版の追随（段階 3 の続き）。** 英語版：命題 4.8 の族の記号を $J_n$ から $V_n$ に（文法 $G^V_n$、集合 $\mathcal P,\mathcal Q,\mathcal R,\mathcal R'$、文字 $r'_i$。主学習器の $J_i$、札 $t_i$、$G_n$ との衝突を避けるため）。データ入手可能性の tools の URL を `517aaff` に更新。日本語版 `japanese/main_JP.tex` を IJFCS 英語版の全訳で置き換えた（題「文脈自由文法の文脈による提示と核による提示：簡潔さの隔たりと有限の観測」、用語は 文脈／核、定理 A–D、§4 の定理 4.7・命題 4.8、§6 の札付きの小節、新しい未解決問題 9.2 まで）。ラベルの集合と定理環境の並びは英語版と一致することを機械的に確認、参照の未定義なし（この環境には luatexja がないため article で代用して検査、PDF は CI の LuaLaTeX で生成、27 頁、未定義参照なし）。定理・証明の内容に変更なし。

**2026-12-02 追記（5）：新しい結果の独立査読（段階 4）。** ChatGPT に定理 4.7・命題 4.8・補題 6.9・定理 6.10・主定理 D の数学的検証を依頼し（`4407a92` に固定、依頼文・原本は `research/external_review_2026-12-02_chatgpt_new_results/`）、総合判定は **局所修正のみで投稿可**（命題文の変更を要する結果・反例なし）。命題 4.8 の証明で最上位の閉包を $\{p_n\}^{\triangleright\triangleleft}=\mathcal P_n$ と誤記していた（正しくは $\mathcal P_n\cup\{a_1,a_2\}$ など、命題自体は成立）のを訂正し、非主性の直接の論証、補題 6.9 の $\nu_i$ の鎖の文言、結論の捕獲条件の記述を英日とも修正。`tools/check_split_family.py` に正確な閉包の検査 (K') を追加。対応表は [`research/REVIEW_RESPONSE_2026-12-02.md`](research/REVIEW_RESPONSE_2026-12-02.md)。

**2026-12-02 追記（6）：新しい結果の Lean 形式化（段階 5）。** ブランチ `kuriyama-mathlib/bootstrap`（PR #186）の phase 96〜101。CI #515（`4136c84`）で両ジョブ成功、ライブラリ全体のビルドと根の監査（`Paper09.Audit`）に統合済み、公理は標準の三つ（propext, Classical.choice, Quot.sound）だけで sorry なし。形式化したもの：定理 4.7（多語の核でも可、`CFG/KernelContextCompression`）、命題 4.8(a)（$G^V_n$ の言語と核の SPP、`Paper09/NonPrincipalGrammar`）と (b)（$S\to AC$、$A\to a_1\mid a_2$、$C\to k_1\mid k_2$ を持つすべての文法に強めた形、`Paper09/NonPrincipalFamily`）、補題 6.9（積と全長の両方、`CFG/LeftCaptureLowerBound`・`CFG/LeftCaptureBudget`）、定理 6.10(b)（積と全長、型付きも、`Paper09/TaggedFamily`・`Paper09/LeftCaptureTotal`）。未形式化：明示的な構成である命題 4.8(c) と定理 6.10(a)（計算機で $n\le3$、$n\le4$ を確認済み）。あわせて前回の phase 95 で壊れていた `FlatFramePresentation` を修復。本文の「Formal verification」段落とデータ入手可能性（Lean の URL を `4136c84`、tools の URL を `19b83ed` に）を英日とも更新。対応表は `KuriyamaMathlib/PAPER09_COVERAGE.md` の「Phases 96–100」。

**2026-12-02 追記（7）：残りの形式化（段階 5 の完了）。** ブランチ `kuriyama-mathlib/bootstrap` の phase 102〜107、CI #523（`7b1a3a3`）で両ジョブ成功。新しく形式化：命題 4.8(c)（ポインタ語の構文解析と反転、$A$ を埋め込んだ文法の文脈表示、$\ell\le n+1$ で $n+1$ に到達、`Paper09/NonPrincipalInlined`）、定理 6.10(a)（$M^\sharp_n$ の文法・強 1-文脈表示・$|N|=2n+1$・$\rho\le n+3$・$\ell\le n+2$、全長はちょうど $2n^2+42n-19$、`Paper09/TaggedPresentation`・`Paper09/TaggedTotal`）、注意 5.3（$H_n$ の生成規則 $28n-22$、核の語 $3\cdot2^n+n^2+2n-3$、全長 $3\cdot2^n+n^2+30n-25$）と系 4.4 の型付きの形（`Paper09/HnTotal`）。新しい監査 61 件の公理はすべて標準の三つ以内、sorry なし。これで定理・補題・命題・系は引用した事実 2.3 を除いてすべて形式化済み。注意と例は一部（注意 5.4 と例 6.8(iii) は未完、対応表に記録）なので、「Formal verification」段落と Abstract の主張をその範囲に合わせて英日とも修正（Abstract は 199 語）。Lean の URL を `7b1a3a3` に更新。

**2026-12-03 追記（1）：注意と例の形式化（段階 5 の補完）。** ブランチ `kuriyama-mathlib/bootstrap` の phase 108〜113、CI #529 で集中監査が成功、`aa58e5a` で根の監査（`Paper09.Audit`）に統合。新しく形式化：例 6.8(iii)（$z_i$ の $b$ を含む最も低い節点の終端の証拠、文脈長の上界、生成規則・位置・右の外側の長さによる単射で $2^n\le(\ell+1)\sum|\alpha|$、全長 $4\cdot2^n\le\text{total}^2$、`Paper09/FlatFrameLowerBound`）、例 6.8(i) の観測者の部分（$s^\flat$ による命題 6.1 の具体例、$M^\flat_n$ の $s^\flat$ 型付き強 1-文脈表示、全長 $\le18(n+4)^2$、許容細分の生成規則の長さの一般的な上界つき、`Paper09/FlatIdealPresentation`）、注意 5.4 の二つの小さな表示（$s_U$ による細分で文脈長 $\le2n$ の強 1-FCP、長さの偶奇による細分で核 $u_i$ と $\Lfl u_{i-1}u_{i-1}\Rfl$ の強 1-FKP、どちらも大きさ $O(n)$、`Paper09/LnRefinements`）、注意 6.2 の二つの例（$s_U$ と $\mathsf I=\{\zeta\}$、$t=\min(\#_{\Lce},2)$ と $\mathsf I=\{2\}$、`Paper09/IdealExamples`）。公理は標準の三つ以内、sorry なし。注意 7.4 は引用結果との比較と未解決問題で、新しい主張はない。これで番号付きの結果は注意と例の主張も含め引用した事実 2.3 を除いてすべて形式化済みとなり、「Formal verification」段落と Abstract を英日とも更新、Lean の URL を `aa58e5a` に更新。

**2026-12-03 追記（2）：Astra の全体査読の依頼文。** 新しい結果（定理 4.7、命題 4.8、補題 6.9、定理 6.10、Theorem D）を入れた後の版（`265762a`）を、全体として査読させる依頼文 [`research/PROMPT_review_astra_2026-12-03.md`](research/PROMPT_review_astra_2026-12-03.md)。Astra はブランチ `09/astra-review-2026-12-03` の `research/external_review_2026-12-03_astra_full/` に、節ごと・指摘 3 件ごとに push し、`PROGRESS.md` で再開位置を記録する。

**2026-12-03 追記（3）：全体査読（Astra S0–S7、ChatGPT S8–S9）への対応。** 判定は ChatGPT が Major Revision・76/100。新しい結果への反例はなく、偽だったのは Algorithm 3 の段落の演算の仮定（Q08）だけ。

- まとめ：[`research/REVIEW_SUMMARY_2026-12-03.md`](research/REVIEW_SUMMARY_2026-12-03.md)
- 対応：[`research/REVIEW_RESPONSE_2026-12-03.md`](research/REVIEW_RESPONSE_2026-12-03.md)

著者の判断で、次の三つを行った。

- **Lean の申告を論文から削除した**（Abstract、序論の Formal verification 段落、データ入手可能性、AI 申告）。
- **新しい命題 6.3（印が二つ以上の項を残す削除でも、核の下界 $3\cdot2^n-n-10$ が残る）を加えた**。検算は `tools/check_two_marks.py`（$n\le5$）。
- 必ず直す 10 件と圧縮を行った。主なものは次のとおり。
  - Algorithm 3 の段落の分割
  - 旧命題 4.6 を定理 4.6 の系に
  - 未解決問題 9.2 の定式化
  - 表 1 の作り直し（$M^\sharp_n$ を追加）
  - 序論と結論の圧縮

番号は、旧 4.6/4.7 が系 4.7/定理 4.6 に、旧 6.3〜6.10 が 6.4〜6.11 に変わった。英語版 31 頁、日本語版 27 頁。

**2026-12-03 追記（4）：新しい二箇所の独立査読。** 対象は命題 6.3 と Algorithm 3 の段落で、ChatGPT の判定は「局所修正のみで投稿可」（FALSE 0、GAP 3・minor）だった。命題 6.3 は全項目 OK で、独立検査は $n\le5$ で一致した。Algorithm 3 の段落は文言を三点直した：パラメータ $s$ の意味、(d$^{\dagger\prime}$) の履歴の限定、拡張演算の必要性の範囲。英日とも反映した。対応は [`research/REVIEW_RESPONSE_2026-12-03_new_parts.md`](research/REVIEW_RESPONSE_2026-12-03_new_parts.md)。

**2026-12-03 追記（5）：分量の圧縮。** IJFCS の目安（およそ 25 頁）に近づけるため、§7 の学習器の説明と証明、Algorithm 3 の段落、§8 の証明、例 6.9、命題 5.5(b) の証明、細かな注意を短くした。英語版は 31 頁から 30 頁（最終頁は約 3 分の 1）になった。

- 主張は変えていない。
- 旧注意 7.4 を一文にしたため、旧系 7.5・旧命題 7.6 はそれぞれ 7.4・7.5 に繰り上がった。
- 削った内容と圧縮の前の原稿は [`archive/2026-12-03_length_cut/`](archive/2026-12-03_length_cut/) にある。

**2026-12-03 追記（6）：分量の圧縮（第 2 回）と削除内容の退避。** 著者の指示で次の四つを行い、英語版を 30 頁から 26 頁（最終頁は約 3 分の 1）にした。

1. §7 から所属質問を用いる学習器の部分を外した（表 2、学習器の定義、型付きの学習器の健全性、主学習器と双対学習器の下界、Algorithm 3）。§7 は正例からの再構成の下界だけを残し、「A data lower bound for learning from positive data」とした。
2. §8（観測器の細分、命題 8.1）を外し、それに依る未解決問題も外した。
3. 例 6.9（平らな例）を外した。
4. 命題 5.5 を注意 5.5 に格下げした。

番号の変化は次のとおり。

- 補題 6.10・定理 6.11 は 6.9・6.10 に戻った。
- §7 は補題 7.1・系 7.2 になった。
- 未解決問題は 8.1・8.2 になった。

2026-12-03 に本文から削った内容（Lean の申告、旧命題 4.6、Algorithm 3 の段落の旧版と詳しい版、§7・§8・例 6.9・命題 5.5 など）は、削る前の英日の原稿 3 組と一覧とともに [`archive/2026-12-03_length_cut/`](archive/2026-12-03_length_cut/) に退避した。

## 何の論文か

#1 の固定有限半群型付け $s:\Sigma^+\to\mathsf S$（有限観測）のもとで、二つの量を調べる。

- **表現の複雑さ**：文脈自由言語を、金澤・吉仲（LATA 2017）の健全な前不動点（SPP）で、有限個の核（語）や文脈によって表すときの大きさ（非終端記号の数、右辺の長さ、核や文脈の長さ）。
- **データの複雑さ**：#1 と同じ正例のみの再構成 $\mathsf{Rec}_s$ の特性データの大きさ。

金澤・吉仲の所属質問付きの dual／primal 学習器への帰結は、応用として扱う。

- **Theorem A（核と文脈の指数的な隔たり、主結果）**：構造を二項の結合 $\lfloor xy\rfloor$ と一項の標識 $\lceil x\rceil$ で $n$ 段に組み、「少なくとも一つの標識を含む」という大域的な認可条件を課した言語 $M_n$（＝ $L_n$ から標識のない一語 $w^*_n$ を除いたもの）を考える。標識の有無を見る 2 元の観測のもとでは、文脈による表示は $2n$ 個のカテゴリーと長さ $2n$ 以下の文脈で済む。同じ文法は長さ $\max(3\cdot2^{n-1}-2,2n+1)$ 以下の核（例）でも表示できる（命題 4.2(c)、2026-11-26 追加）。一方、核による表示は、どの観測のもとでも $\rho\,|N|\max(\kappa,1)\ge3\cdot2^{n-1}-1$ で、上界と $O(n)$ 倍の範囲で一致する。隔たりは証人の長さにある。認可条件がなければ（$L_n$）どちらも $O(n)$。
- **応用（§5）**：この下界は文法についての主張で、学習モデルによらない。帰結として、#1 の正例のみの再構成 $\mathsf{Rec}_s$ は $M_n$ に $\|K\|^3\ge3\cdot2^{n-1}-1$ の特性データを要する（#1 に無い下界）。所属質問付きの primal 学習器は収束までに $2^{\Omega(n)}$、dual 学習器も長さ $3\cdot2^{n-1}-2$ 以上のデータを要する。
- **Theorem B（観測の細分化、§6）**：型付けを細かくすると、strong と very weak の FCP で定まるクラスは広がり、very weak（＝weak）FKP で定まるクラスは狭まる（型付きの核は型で均質な通常の核にすぎない）。weak FCP はこの型に従わず、細分化で単調でない（$s_0$ から 2 元の指示型付けへ）。どちらも 2 元半束 $U_1$ で、どの $k\ge1$ でも厳密。型付き VW-FKP = W-FKP。型なし weak FCP は観測を足すと保存されない（KY2017 Lemmas 8, 12, 13 を引用、原文と照合済み）。
- **系（既知の帰結、§5.3）**：どの $s$ でも $\mathcal C^{\rm cf}_s$ は型なし weak 1-FKP（階数 2）で、型なし primal 学習器一つが $\bigcup_s\mathcal C^{\rm cf}_s$ を同定する。#1 Prop 9.7 から直ちに従う。

序論は数理言語学寄りで、FCP/FKP を「カテゴリーを有限個の文脈で名指すか、有限個の例で名指すか」として、数の一致を持つ小さな英語断片（例 1.1、`tools/check_toy_example.py` で確認）で説明している。言語学的な例は数学的な概念の説明であり、自然言語についての実証的な主張はしない。

## 既知との境界

- 型付き学習器と型付き very weak 性質の対応は Yoshinaka (2015) の sorted 枠組みの特殊例（新規性なし）。
- 型付き文脈集合は Kanazawa–Yoshinaka (2023) の拡張正則閉包に入る。新しさは観測器どうしの比較と核（primal）の側。

## 状態

証明はすべて Claude（2026-11-24〜27）。模擬査読は 9 回（ChatGPT 4 回、Astra 3 回、Claude 2 回）で、主定理への反例なし。最後の Astra の重点査読（2026-11-28、`61f8a16`）の判定は Minor Revision で、その修正は反映済み。#1 の arXiv 版の番号照合は済み。人間による監査は未。未解決：weak 1-FCP の単調性、任意の型付けでの VW/W-FCP の分離、観測器なしの枠の全長の指数（未解決問題 7.3）。
