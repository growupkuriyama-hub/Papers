# 02 一次文献

「読めた範囲」は今回このセッションで確認した範囲。本文を読めなかったものは要旨・書誌情報だけを根拠にし、その旨を書く。

## 1. 最優先：Perfors, Tenenbaum & Regier (2011)

**書誌** [KNOWN, 書誌確認済み]：A. Perfors, J. B. Tenenbaum, T. Regier, "The learnability of abstract syntactic principles", *Cognition* 118 (2011) 306–338, doi:10.1016/j.cognition.2010.11.001。PDF の所在（UCI の講義資料サイト）と書誌は検索で確認。本文の全文精読はしていない（以下は要旨・講義資料・一般に知られた内容に基づく）[部分的に UNVERIFIED]。

**何を観測し、何を与え、何を学習したか**：
- 観測：CHILDES（Adam コーパス）の大人の発話を品詞列の**型**に変換したもの。コーパスの一部から全体（2,338 型）までの段階。
- 事前に与えたもの：文法の種類（平板なリスト、正則文法、文脈自由文法）と、その中の手作りの文法。品詞。
- 学習：ベイズ事後確率で文法の**種類**を選ぶ。十分なデータでは階層的（文脈自由）文法が選ばれ、その文法は複雑主語の疑問文を正しく生成する。
- 証明か実験か：計算実験（特定の文法の比較）。

**今回との差**：
| 観点 | Perfors ら | 今回 |
|---|---|---|
| 比較の単位 | 文法の種類（平板・正則・CFG） | **同じ文法の上の位置指定規則**（変換）。O1 型の上書きを仮説に含める |
| 疑問文 | CFG が直接生成（変換なし） | 平叙文からの前置規則を選ぶ |
| O1（安価な上書き） | 扱っていない（Berwick ら 2011 の批判点） | 定理 M：差は O(1) で上から抑えられる。DSL では差がちょうど 1 トークン |
| 何が勝因か | 階層文法の再利用による事前確率の優位 | **前置副詞節つき疑問と補文述語の疑問という二種の非診断データ**が FIRST と LAST を否定し、残る最小規則を**表現の原始操作**が決める |
| 必要なバイアス | 階層文法を仮説に含めること | 支配による指定が原始的であること（B1u）。線形のみなら混合規則が勝つ（反例 D2） |
| 実データの数 | 型の頻度 | 決定的な例・各種非診断例の件数を分母つきで測定 |

結論：Perfors らは「階層文法の種類が選ばれる」ことを示したが、**その文法の内部で構造依存の変換が選ばれる理由**は示していない。今回の定理 D はその部分を正確に答える：二種の非診断データで構造感受性は強制されるが、一様な支配参照は表現の事前選択による。重複は「圧縮が階層を選ぶ」という大枠にとどまる。

## 2. POS と構造依存性

- Crain & Nakayama (1987) "Structure dependence in grammar formation", *Language* 63:522–543 [KNOWN、Yedetore ら 2023 の文献表で書誌確認]。3–5 歳児の誘発産出。構造に依存しない規則が予測する型の誤りは観測されなかった（よく知られた結果。本文は今回読んでいない）。
- Pullum & Scholz (2002) *The Linguistic Review* 19 [KNOWN、本文未読]。決定的な例の頻度を問題にした。
- Legate & Yang (2002) *The Linguistic Review* 19 [KNOWN、本文未読]。決定的な例は極めて少ないと反論。具体的な割合は今回確認していない [UNVERIFIED]。今回の測定（極性疑問 57,732 件中 2 件）は同じ方向。
- Reali & Christiansen (2005) *Cognitive Science* 29（bigram 統計）；Kam, Stoyneshka, Tornyova, Fodor, Sakas (2008) "Bigrams and the richness of the stimulus", *Cognitive Science* 32(4):771–787 [書誌確認]。bigram の成功は偶然の語連鎖に依存すると反論。今回の O4（有限状態の近道）と関係する。
- Berwick, Pietroski, Yankama, Chomsky (2011) "Poverty of the stimulus revisited", *Cognitive Science* 35:1207–1242 [書誌確認]。Perfors ら・Reali & Christiansen・Clark & Eyraud を批判。今回の定理 M は彼らの「階層文法を選んでも誤った変換を排除しない」という批判の形式化にあたる。
- Clark & Lappin (2010/2011) *Linguistic Nativism and the Poverty of the Stimulus*, Wiley-Blackwell [書誌確認、本文未取得]。
- MacWhinney (2004) *Journal of Child Language* 31 [KNOWN、前回確認]。

## 3. 簡潔さ・MDL

- Chater & Vitányi (2007) "'Ideal learning' of natural language: Positive results about learning from positive evidence", *Journal of Mathematical Psychology* 51 [KNOWN、本文未読]。普遍記述言語での予測誤差の総和の上界。**加法定数を除いて**符号に依存しない。今回の O2・定理 M はこの「定数」が問題の全部であることを示す。
- Yang (2017) "One Model for the Learning of Language"（arXiv 1711.06301）[書誌確認]。Perfors らの少数の候補比較を、暗黙の仮説空間（プログラム）での探索に拡張。今回の DSL の全列挙はその極小版で、違いは O1 型の上書きと線形・支配の原始操作を明示的に比較している点。

## 4. ニューラルモデルの比較研究（今回の二分法と同じ形の実験結果）

- McCoy, Frank, Linzen (2020) "Does syntax need to grow on trees? Sources of hierarchical inductive bias in sequence-to-sequence networks", *TACL* 8:125–140, doi:10.1162/tacl_a_00304 [書誌・要旨確認]。<cite index="22-1">For both tasks, the training set is consistent with a generalization based on hierarchical structure and a generalization based on linear order.</cite> 要旨によれば、木構造のモデルだけが一貫して階層的な汎化をした。
  **今回との関係**：定理 D1/D2 は「訓練データが同じでも、原始操作（支配か線形か）で汎化が分かれる」ことを、小さな規則言語で**証明**したもの。McCoy らの実験結果の形式的な対応物で、さらにどの訓練データ（(a) と (b)）が分岐の前提かを特定している。
- Yedetore, Linzen, Frank, McCoy (2023) "How poor is the stimulus? Evaluating hierarchical generalization in neural networks trained on child-directed speech", *ACL 2023* 9370–9393, doi:10.18653/v1/2023.acl-long.521 [書誌・要旨確認]。CHILDES で訓練した LSTM・Transformer は、<cite index="16-1">both model types generalize in a way more consistent with an incorrect linear rule than the correct hierarchical rule.</cite>
  **今回との関係**：定理 D2 は、構造感受的だが線形の指定しか持たない学習者が「線形型の誤り」を出すことを予測する。Yedetore らの結果はこの予測と整合する（ただしニューラルモデルの表現は DSL_seq と同じではない）。

## 5. データ資源

- UD-English-CHILDES（Yang ら 2025、arXiv 2504.20304）[前回確認]：gold と silver の UD 木。今回の測定に使用。

## 6. 未取得・未確認

- HAL の論文（hal-01965942）：Anubis により取得不能。
- Clark & Lappin 本文、Legate & Yang 本文、Pullum & Scholz 本文、Perfors らの本文全体、Ambridge, Rowland & Pine (2008) の子どもの誤りの研究、Diessel & Tomasello の関係節獲得。
- **結論を覆し得る先行研究**：(i) 規則言語（変換）の選択で前置副詞節・補文の証拠を使った先行研究があれば、定理 D の新規性は「証明と実測」に限られる。今回の検索では見つけていないが、網羅的ではない。(ii) Perfors らの本文に変換の比較がある可能性（講義資料から見る限りない）。
