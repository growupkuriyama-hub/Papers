# 第1段階：初読の記録

- 対象：`main` の `62bde946209b77292823a5ef9f857bc16bd53624`（2026-12-26 14:29 UTC）
- 読んだもの：`main.pdf`（27頁）、`main.tex` と、そこから読み込まれる英語版 .tex 8本だけ。行番号は .tex のもの。
- 手順についての申告
  - ファイルの表示を一度に行ったため、第7節（obstruction.tex）と結論が、第2節後半〜第6節より先に目に入った。第7節の「つまずき」は、この順序の影響を受けている。
  - ブランチの有無を調べたとき、過去のブランチ名の一覧が表示された。内容は一つも開いていない。
  - リポジトリの CLAUDE.md は「プロジェクトの文書」に当たると判断し、読み込んでいない。

## 1. 序論だけを読んだ時点で理解した主結果

1. 有限半群への型付け s を固定し、「同じ型の語が文脈を一つ共有すれば分布が等しい」言語だけを対象とする。
2. 穴が一つの文脈だけで比べるとき、文法の大きさと「規則を使う最短文の長さ」の多項式で足りる正例が必ずあるのは、最小イデアルの外の冪等元に写る語どうしが可換なとき、かつそのときに限る。
3. そうでなければ、どの方法でも指数長の一文が必要な言語の族がある。
4. 二つ穴の条件まで言語に課せば、どの型付けでも多項式で足りる。
5. ただし 4 は「同じ言語を学ぶ費用が下がる」のではなく「難しい言語が対象から外れる」ことによる（序論 1.2 節の W_n の例で気づいた。要旨では気づかなかった）。

## 2. 未定義の語・定義より前に使われている語

| 箇所 | 語 | 内容 |
|---|---|---|
| 要旨 main.tex 77–97 | reconstruction operator, characteristic sample, rule thickness, semantic locking sequence, word-based operator | 五つとも要旨だけでは意味が取れない。特に semantic locking sequence は定義 2.5(d) まで説明がない |
| classification.tex 68–69 | “some targets”, “characteristic sample of every operator that succeeds on the class” | target / operator / succeeds の定義は 2.4 節。characteristic sample の説明は 1.3 節（212行）が最初 |
| 78–82 | rule thickness | 直観的説明はあるが、「規則を使う最短の**文**」であって最短の部分木ではないことは定義 2.3 の後でようやく分かる |
| 52–73 | hole | 「穴が一つ／二つの文脈」を主結果で使うが、文脈と穴の式は 1.2 節で初めて出る |
| 89–101 | marked letter | s_U では ⌈⌉ だけが marked。次の段落の s_B では四つの括弧すべてが ζ になる。「marked」が文字の性質なのか型付けの性質なのか迷った |
| 44–51 | sorts | [13] を知らないと「types serve as sorts」は読めない |
| learning.tex 33, 334 付近 | nf_s, Bd_s, cnt_s | 3.4 節で使い、定義は 5.1 節 |
| learning.tex 135 | “using Section 4” | 所属判定の証明が、後の節にある automaton との積の構成に依存する |
| period.tex 129–134 | cut records, sites | 「同じ cut records を二度使う」とあるが、cut record の定義は次の 6.3 節 |
| period.tex 168 | 𝖥t₁ ∪ 𝖥t₂ ⊆ 𝖥 | 集合と元の積の記法が説明されていない |

## 3. 二度読まないと分からなかった文

- classification.tex 106–107 “follow unary branches to a required rule and use unary branches below it”。rule thickness が O(n) である理由が一文に押し込まれている。
- classification.tex 166–170 “the very same operator works in both cases … The extra condition restricts the targets”。演算子は同じ、対象の言語は減る、という二点の関係。
- classification.tex 494–501 X の class と representative。A が導出しない組も代表元に数える点が要だが、“Realization is needed only to define this class” の一文がかえって分かりにくい。
- learning.tex 7–10 学習者は「仮説が生成しない例が来たときだけ作り直す。例外は最初の反復」。例外の理由は 3.5 節まで分からない。
- growth.tex 13–17 補題 4.1 “The two occurrences may be cut differently”。二つの組が χ の別々の場所に、別々の切り方で現れてよい、という意味だと分かるまで読み返した。
- growth.tex 39–46 automaton の状態を成分の両端に付ける段落。
- completion.tex 199–219 どの写しを残し、何を記録し、何を記録から落とすか。図がなく、三度読んだ。
- period.tex 165–176 (t,𝖥) が二度現れるときの t₁, t₂, e₁, e₂ の役割。
- period.tex 234–252 「内側の端点を一つだけ省いて記録する」理由。ラベルの並べ替え y₂y₄y₁y₃ が、隣り合うラベルに省いた頂点を含めないためだと気づくまで進めなかった。
- obstruction.tex 151–158 補題 7.4 “if this language is nonempty” が、どの主張にかかるのか。

## 4. なぜ要るのか分からなかった段落

- classification.tex 569–581 cl(n) と定理 2.8 (ii)。主定理の証明では使われず、最後まで役割が分からなかった。
- classification.tex 402–417 TC(s) の判定法。主結果と独立。
- classification.tex 468–481 locking sequence の存在証明。標準的事実を引用したうえで再証明している。
- learning.tex 381–398 順序の例。最初の反復での作り直しの動機だが、338行までの流れから離れて長い。
- period.tex 99–109 LI∨Grp の段落。前稿との比較のためだけにあり、証明の流れの途中にある。

## 5. 読み終えた時点の疑問（第2段階で調べる）

1. 二つ穴の条件はどれほど強いか。定理 5.1 は「同じ長さの語が多項式個の類にしか分かれない」と言う。すると {w#w^R} のような基本的な言語も、どの有限の型付けでも外れるのではないか。
2. 定理 5.1 から出る多項式の次数はいくつか。
3. (c) の locking sequence は「短いものが一つある」という主張で、任意の text での収束の速さは述べていないのではないか。
4. 補題 6.6 の道の数え上げと、補題 7.2 の境界の一意性は、本当に細部まで成り立つか。
