# ChatGPT の IJFCS 版査読（2026-12-01）への対応

- 査読：`external_review_2026-12-01_chatgpt_ijfcs/review_09_ijfcs_chatgpt_2026-12-01.md`。対象は c7410f0 の `main.tex`。判定 Minor Revision、86/100、FALSE 0・GAP 0・OVERCLAIM 2・MINOR 10。Corollary 4.4 は「成立」、Remark 5.3 の算術も独立に再計算して一致。
- 対応した版：この文書と同じ commit の `main.tex`（IJFCS の版面で 28 頁、未定義参照なし、はみ出しなし、全頁の上端と表の頁を目で確認）。
- 変わった定理・証明などの環境は 3 個だけ：Theorem A の見出しの参照（C02）、Prop 6.3 と Theorem 6.4 の証明（C01、Corollary 4.4 の引用に置き換え）。主張はどれも変えていない。

| ID | 分類 | 対応 |
|---|---|---|
| C01 | MINOR | Prop 6.3 と Theorem 6.4 の証明で、Corollary 4.4 と同じ論証の繰り返しを削り、Lemma 4.2・Theorem 4.3・Corollary 4.4（型付きは Lemma 3.5）の引用にした。Corollary 4.4 の後の一文を「この系から導かれる」に。Lean の証明はこれまでどおり（主張は不変） |
| C02 | MINOR | Theorem A の見出しの参照に Lemma 3.5 を追加 |
| C03 | OVERCLAIM | 表 1 の見出しを「L_n の型なしの文脈・核表示と、s_U 型付きの文脈表示について、挙げた構成は両尺度で O(n²)」に限定 |
| C04 | MINOR | 表 2 の見出しに「L_n との比較つき」、primal の行に「型なし、または任意の固定観測子で型付き」を追加 |
| C05 | MINOR | 結論の冒頭を「観測子なしでは積の大きさで、固定の印の観測子の下では総長で指数的に違いうる」に。結論にも「M_n の型なしの最適総長が多項式倍を超えて違うかは未解決」を明記。指数の基準が族のパラメータ n であることを Abstract と結論に明記 |
| C06 | MINOR | 結論の「product size bounds the data」を「核の積の大きさの下界が、Rec_s と固定パラメータの primal learner のデータ下界を与える」に |
| C07 | OVERCLAIM | Abstract・導入・結論の「enlarges / shrinks」を「包含に関して、広がることはあっても狭まらない（核は逆）」に。導入に「弱 FCP については単調性を主張しない」を追加 |
| C08 | MINOR | 韻律（Hyman 2006）への言及を、導入と結論から外して Prop 5.5 の直前の一文にまとめた |
| C09 | MINOR | **一部対応**：表 2 を学習の節（§7）に移した。Kanazawa の Algorithm 3 の段落は、Lean で形式化済み（Kanazawa の同定定理を前提）の主張を含むので、今回は残した |
| C10 | MINOR | Abstract を 184 語に短縮（族のパラメータ n、包含は非厳密であることを明記） |
| C11 | MINOR | 表の列幅を、列間隔（6pt）込みで版面 12.7 cm に収まるよう縮めた（表 1：11.8 cm＋間隔、表 2：12.1 cm＋間隔）。**組版の不具合を発見して解消**：表 1 と表 2 が同じ頁に [t] で並ぶと、表の下の本文が重なって印刷されていた。表 2 を §7 に移して解消し、両方の頁を目で確認 |
| C12 | MINOR | AI の申告から「among others」を外し「including Anthropic's Claude and OpenAI's ChatGPT」に。形式検証の範囲と例外は §1 に書いてあると明記。ほかに実質的に使った AI ツールがあれば、著者が名前を足すこと |

## 残り

- AI の申告に載せるツール名の最終確認（著者）。World Scientific の一次方針の確認（著者）。
- Lean：Corollary 4.4 と Remark 5.3（論文が仕上がってから）。
