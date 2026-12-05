# PROJECT2 POS — Round 3: Emergence of Structure Dependence from Joint Grammatical Learning

統合版。各節は round3-emergence/ の同名ファイルそのもの（証明は省略していない）。branch project2/poverty-of-stimulus-research、基点 main 04b687c。


---

<!-- file: 00_PROGRESS.md -->
# 00 PROGRESS — Round 3：構造依存性は共同文法学習から創発するか

## 状態（2026-12-04 17:33 JST 開始）

| 項目 | 値 |
|---|---|
| 基点 | `main` = `04b687c`（`git ls-remote` で確認、変化なし） |
| 前回までの履歴 | このコンテナのローカルブランチ `project2/poverty-of-stimulus-research` に HEAD `8a30f8e`（Round 1 末尾 `7227e92` を含む）がそのまま残っていた。bundle `project2-pos-transfer.bundle` も `verify` 成功、`list-heads` = `8a30f8e`。取り込み作業は不要だった |
| リモートの同名ブランチ | 無し |
| push 権限 | **今回も拒否**（`add_repo(push)`、1 回だけ確認）。ローカル commit・bundle・ZIP・Project 保存に切り替え |
| 保存先 | `research/project2-poverty-of-stimulus/round3-emergence/` |

## データアクセスの確認

| 資源 | 結果 |
|---|---|
| childes.talkbank.org, git.talkbank.org, huggingface.co, osf.io | シェルからの接続は egress proxy が拒否（HTTP 403）。迂回しない |
| UD_English-CHILDES（GitHub, UniversalDependencies, dev ブランチ `9735fe4`） | 取得成功。gold UD 木、48,183 文、CC BY-SA 4.0 |
| UD-CHILDES silver（GitHub, xiulinyang, `c313f5f`） | 取得成功。silver UD 木、1,197,471 文、11 児、話者役割・文タイプ・月齢つき |

計測は研究者側の集計に限る（解析木を学習モデルの入力にしない）。

## 記録（commit ごと）

| SHA | 内容 |
|---|---|
| 7fdad5e | 進捗ファイル、データ監査の定義を事前固定 |
| c9c01c3 | UD-English-CHILDES の監査（重複除去、手作業判定） |
| e8dfd55 | 実験の条件と指標を事前固定 |
| 26673a1 | DSL の全列挙 MDL 実験と結果 |
| 405a028 | 条件 (b) の監査（定形 Aux、v7）、付加疑問の監査、03、05（定理 M）、06（定理 D・命題 S） |
| d87abe4 / ab90670 | 08 の結果、07、01、02 |
| a33f5aa | 04、09、10、11、12、失敗ルート、code/README |
| （この commit） | 00 の更新、統合版 PROJECT2_POS_EMERGENCE_FULL.md |

## 結果の要約

- 主結果：定理 D（位置指定の二分法）。前置副詞節つき疑問 (a) と補文述語の疑問 (b) があれば、支配を原始とする規則言語では H が唯一の最短規則（差 1 トークン）、線形のみの言語では「副詞節は飛ばすが主語内は線形」の混合規則が唯一の最短規則（複雑主語のすべてで誤る）。
- O1：定理 M。表面述語で切り替えられる仮説クラスでは MDL の差は O(1)。差の増加は E1 の形では不可能。
- 実測（大人 549,010 発話）：決定的な極性疑問 2、(a) 約 170、(b) 約 4,000、決定的な付加疑問 18。
- 判定：条件付き GO（E1 から E3 へ方向転換）。採点 54 / 68 / 60。
- 次の命題：`12_NEXT_PROMPT.md` の D★。

## 保存

push は拒否されたため、ローカル commit、`project2-pos-emergence.bundle`（`main` = 04b687c を前提とする main..branch）、`project2-pos-emergence.zip`、claude.ai Project への統合版の保存で保管する。

---

<!-- file: 01_BASELINE_AUDIT.md -->
# 01 前回までの基準と限界の監査

| 成果 | ラベル | 今回の扱い |
|---|---|---|
| Round 1 命題 N（平叙文だけでは H/L を区別できない） | [PROVED]、ただし平叙文の分布を同一に設定した帰結（尤度同一性） | O3 の特別な場合として残す。POS の解明とは主張しない |
| Round 1 定理 C（Le Cam 二点法、保存則） | [PROVED] | 基準結果。今回は使わない |
| Round 1 定理 E（不在の罰 Φ） | [PROVED] | 間接否定証拠の量の上界。今回の待ち時間（`07` §2）と同じ方向 |
| Round 1 命題 R（構造の相対性） | [PROVED] | 今回の O2（符号依存）の先駆け。定理 D は「どの表現特徴で反転するか」を一つに特定した |
| Round 2 定理 A（𝔉 で文頭文脈 1 つと標準的な文末文脈 1 つが X = L(NP) を決める） | [PROVED]（𝔉 に固定、Yoshinaka 2015 の FCP の特殊化） | 今回の学習者が使う構文木の「NP 部分」の根拠。Adv・VP・S の娘構造の分布的同定は未証明 |
| Round 2 命題 W（局所窓＋最初/最後の失敗） | [PROVED] | 今回 O4 の一部。一般の正則関数は未排除 |
| P★★（一般の端の定理） | [CONJECTURE] → 今回、ChatGPT 案の反例を検査し**受理**（`05`） | 分布的範疇と著者の非終端記号は同一視できない。今回はこれ以上追わない |
| Round 2 で事前に与えたもの | B1（疑問文規則が範疇を参照）、B2（範疇は全称的合成）、B3（疑問文と平叙文で範疇を共有） | 今回の主題は B1 の選択。B1 を B1a（何らかの構成素を参照）と B1u（支配による一様な参照）に分ける |

## 前回の限界のうち今回解消したもの

1. 実データの主要頻度が未測定 → 測定した（`03`）。決定的な極性疑問は大人の 57,732 極性疑問中 2 件、前置副詞節つき疑問は約 170 件、補文に定形 Aux がある極性疑問は約 4,000 件、決定的な付加疑問は約 18 件。
2. O1（安価な上書き）が未検討 → 一般の上界（定理 M）と、DSL 内の正確な差（定理 D）。
3. 有限状態の近道 → 命題 W に加えて、出力の正しさが位置を決める補題（O4.1）。正則分離そのものは未解決。

## 前回の限界のうち残るもの

- 学習者は構文木を与えられている（今回も）。Round 2 は NP しか分布的に同定していない。
- 指数分離はない（今回、定理 M により一般には不可能と分かった）。
- 人間の子どものデータは産出・理解とも扱っていない。

---

<!-- file: 02_LITERATURE.md -->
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

- McCoy, Frank, Linzen (2020) "Does syntax need to grow on trees? Sources of hierarchical inductive bias in sequence-to-sequence networks", *TACL* 8:125–140, doi:10.1162/tacl_a_00304 [書誌・要旨確認]。要旨によれば、疑問文形成と時制の再屈折の二課題で、訓練データは階層的な汎化とも線形の汎化とも整合するように作られており、調べたアーキテクチャの要因のうち一貫して階層的な汎化をもたらしたのは木構造のモデルだけだった。
  **今回との関係**：定理 D1/D2 は「訓練データが同じでも、原始操作（支配か線形か）で汎化が分かれる」ことを、小さな規則言語で**証明**したもの。McCoy らの実験結果の形式的な対応物で、さらにどの訓練データ（(a) と (b)）が分岐の前提かを特定している。
- Yedetore, Linzen, Frank, McCoy (2023) "How poor is the stimulus? Evaluating hierarchical generalization in neural networks trained on child-directed speech", *ACL 2023* 9370–9393, doi:10.18653/v1/2023.acl-long.521 [書誌・要旨確認]。要旨によれば、CHILDES の子ども向け発話で訓練した LSTM と Transformer は、表層統計はよく捉えたが、極性疑問の汎化は正しい階層規則より誤った線形規則に近かった。
  **今回との関係**：定理 D2 は、構造感受的だが線形の指定しか持たない学習者が「線形型の誤り」を出すことを予測する。Yedetore らの結果はこの予測と整合する（ただしニューラルモデルの表現は DSL_seq と同じではない）。

## 5. データ資源

- UD-English-CHILDES（Yang ら 2025、arXiv 2504.20304）[前回確認]：gold と silver の UD 木。今回の測定に使用。

## 6. 未取得・未確認

- HAL の論文（hal-01965942）：Anubis により取得不能。
- Clark & Lappin 本文、Legate & Yang 本文、Pullum & Scholz 本文、Perfors らの本文全体、Ambridge, Rowland & Pine (2008) の子どもの誤りの研究、Diessel & Tomasello の関係節獲得。
- **結論を覆し得る先行研究**：(i) 規則言語（変換）の選択で前置副詞節・補文の証拠を使った先行研究があれば、定理 D の新規性は「証明と実測」に限られる。今回の検索では見つけていないが、網羅的ではない。(ii) Perfors らの本文に変換の比較がある可能性（講義資料から見る限りない）。

---

<!-- file: 03_DATA_AUDIT.md -->
# 03 実データ監査（UD-English-CHILDES）

すべて**研究者側の測定**。解析木は数えるためだけに使い、学習モデルには与えない。数字はすべてこのコンテナで実行したスクリプトの出力（`code/*_output.txt`）。手作業の判定は筆者（Claude）1 名によるもので、評定者間一致は取っていない。

## 1. 資料

| 資料 | 版 | 内容 | ライセンス |
|---|---|---|---|
| UD_English-CHILDES（gold） | GitHub UniversalDependencies, dev `9735fe4` | 人手 UD 木 48,183 文（3 ファイル） | CC BY-SA 4.0 |
| UD-CHILDES silver | GitHub xiulinyang, `c313f5f` | 自動 UD 木 1,197,471 文、11 児（Abe, Adam, Brown, Emma, Laura, Lily, Naima, Roman, Sarah, Thomas ほか）、話者役割・文タイプ | CC BY-SA 4.0 |

childes.talkbank.org・HuggingFace・OSF はこの環境の proxy が 403 を返したため使っていない（迂回なし）。原典の CHAT 転記は見ていない。

**重複除去**：silver では同じ `sent_id` が複数ファイルに現れ、379,442 件の重複を除いた。除去後の件数を報告する。除去は最初に現れたファイルに帰属させるので、**ファイル別の数は順序に依存する**（総数だけを主張に使う）。

**話者**：子ども = Target_Child, Child, Sibling, Brother, Sister。それ以外（Mother, Father, Investigator など）を大人として数えた。silver の大人発話は重複除去後 549,010。

## 2. 定義（事前に固定し、その後に改めたものは明記）

- **Q_STRICT**：根の左に倒置した AUX があり、その前に主語がない疑問文（v2 で導入。v1 は場所倒置 "Here's one that…"・付加疑問・言い直しを大量に誤検出したため。**事後の修正**）。
- **POLAR_STRICT**：Q_STRICT のうち wh 語で始まらないもの。
- **DECISIVE_STRICT**：POLAR_STRICT のうち、主語の部分木に AUX を含むもの。
- **PRE_ADVCL_NOTAG**：Q_STRICT のうち、倒置 AUX より前に AUX を含む advcl があり、文末が付加疑問でなく、because で始まらないもの（v3、**事後**）。
- **comp（条件 b）**：Q_STRICT のうち主語が AUX を含まず、根の後ろにある節的従属部（ccomp/xcomp/advcl/obj/csubj）が AUX を含むもの。v6 は UPOS AUX のすべて、v7 は VerbForm=Fin の AUX に限った（v6 の手作業監査で非定形の be/being の誤検出が見つかったため。**事後**）。
- **付加疑問**：文末が AUX (PART)? PRON + "?"。主語が AUX を含むと解析されたものを抜き出した。

## 3. 数値（大人の発話、silver、重複除去後）

| 項目 | 自動抽出 | 分母 | 手作業の精度 | 推定実数 |
|---|---:|---:|---|---|
| 倒置疑問 Q_STRICT | 91,079 | 549,010 発話 | — | — |
| うち極性 POLAR_STRICT | 57,732 | 91,079 | — | — |
| **決定的な極性疑問**（複雑主語＋主節 AUX 前置） | 15 | 57,732 | 全数判定：1/15 | **1**（"Is the ball you were speaking of in the box with the bowling pin?"） |
| 同、回帰的探索（下記 §4）で追加 | — | — | — | **+1**（Naima："Do the animals that are patients there get fed every day?"） |
| **(a) 前置副詞節つき疑問**（付加疑問・because を除く） | 224（極性 84） | 91,079 | 30/40 = 0.75 [0.60, 0.86] | **約 170**（95% 区間 134–192） |
| **(b) 補文・従属節に定形 AUX を含む極性疑問**（主語は単純） | v7: 4,610（全疑問 6,308） | 57,732 | 35/40 = 0.875 [0.74, 0.95] | **約 4,000**（3,400–4,360） |
| 同 v6（非定形を含む） | 4,935（全疑問 6,820） | 57,732 | 23/30 = 0.77 [0.59, 0.88] | — |
| 付加疑問 | 26,635 | 549,010 | — | — |
| **複雑主語の付加疑問**（主語内に定形 AUX、付加部は主節 AUX を写す） | 224（解析器の抽出） | 26,635 | 全数判定：18/224 = 0.080 [0.051, 0.123] | **18** |

区間は Wilson 95%（手作業の精度について）。推定実数は「抽出数 × 精度」で、**再現率は推定していない**（§4）。発話は子ども・セッションごとに集まっているので、独立標本の区間は実際より狭い（クラスタ補正なし）。

### 決定的な付加疑問 18 件（全数判定で受理したもの、抜粋）

- "And Julian who was running the class had a guitar didn't he?"
- "The men who were driving the dustbin wagon and throwing the bags in weren't the usual men were they?"
- "People who are feeling a bit sick don't eat icecreams do they?"
- "Well the car you're playing with on the table is a red car isn't it?"
- "And the shoes we've put in a box were clean weren't they?"

棄却の主な理由：分裂文（"It's Karen and Laura who are going…"）、左方転位（"The lorry that you got for Christmas you were using it…"）、関係節に AUX がない（"The packet they all came in is orange…"）、付加部が別の節に係る、文の途中で切れている。

### 子どもの発話（参考）

子どもの POLAR_STRICT 7,881 件のうち DECISIVE_STRICT は 0（Wilson 上限 0.00049）。子どもが複雑主語の極性疑問を作る機会はこの資料ではほとんど観測できない。

### gold（人手の木、3 ファイル）

大人：POLAR_STRICT 2,513、DECISIVE_STRICT 2（判定 1/2；"Is the ball you were speaking of…" は silver と同じ文）、PRE_ADVCL_NOTAG 5（判定 5/5 で受理、例 "If it's hot won't it burn you?"）。gold は silver と重なる部分集合なので独立の追加証拠ではない。

## 4. 再現率の確認

- 大人の "?" で終わり、AUX で始まり、who/that/which とその後ろの AUX を含む発話を正規表現で抽出：2,573 件。無作為 60 件に決定的な例は 0（`recall_scan_output.txt`）。
- 絞り込んだ探索（273 件）で解析器が取りこぼした決定的な例を 1 件発見（上表の Naima）。

結論：決定的な極性疑問は**大人の 57,732 件の極性疑問に対して 2 件程度**。解析器の取りこぼしがあり、真の数はこれより多いかもしれないが、**数百のオーダーではない**（正規表現探索で上限を確認した範囲）。

## 5. 主張に使う量

| 証拠 | 大人の発話 549,010 件あたり | 性質 |
|---|---|---|
| 決定的な極性疑問 | 約 2 | 診断的（Round 1 の P★ を直接支える） |
| 決定的な付加疑問 | 約 18 | 診断的。位置指定を疑問文と**共有する**ときだけ疑問文に効く（命題 S） |
| (a) 前置副詞節つき疑問 | 約 170 | 非診断的。FIRST を否定する |
| (b) 補文の定形 AUX つき極性疑問 | 約 4,000 | 非診断的。LAST を否定する |

**限界**：英語 11 児のみ、silver は自動解析、判定は 1 名、再現率は未推定、クラスタ補正なし、音声情報なし（付加疑問と極性疑問の区別は表記の "?" に依存）。

---

<!-- file: 04_MODELS_AND_CODING.md -->
# 04 モデルと符号（情報会計）

## 1. 比較する仮説の族（依頼書 §5.2 との対応）

| 族 | 今回の具体化 | 状態 |
|---|---|---|
| A 階層共有 | DSL_dom（`DAUGHTER` を含む）。疑問文と付加疑問で同じ位置指定を共有（C3） | 全列挙＋証明（定理 D1, D3） |
| B 線形・独立 | DSL_seq（`FIRST`/`LAST`/`AFTER`）。共有を破壊した C4。局所窓（Round 2 命題 W） | 全列挙＋証明（D2）。一般の正則関数は未排除（O4） |
| C 混合 | 同じ DSL の中で、線形・支配・上書き `IF CX` を自由に選べる（DSL_dom がこれにあたる） | 全列挙（≤ 7 トークン） |
| D oracle | C6：正解規則を与える | 上限としてのみ |

## 2. 情報会計

| 項目 | 内容 |
|---|---|
| 世界 | 𝔉⁺（`08` §0.1）：前置副詞節、主語・目的語関係節（中央埋め込み）、補文、助動詞 2 種、付加疑問。候補世界は「位置指定規則」で区別される |
| 訓練観測 | 平叙文と疑問文（または付加疑問）の**対**、および平叙文の**構文木**（S の娘の範疇）。極性疑問の正解位置は対から読める。**負例なし、所属質問なし** |
| 事前知識 | 構文木（範疇 S, NP, Aux, VP, Adv, RC と S の娘の区切り）、操作の種別（どの Aux を前置するかという問題設定）、規則言語（DSL）、符号（一様費用）。**主節位置そのものは与えない** |
| 学習目標 | 診断領域（複雑主語、深さ 2、未知名詞、副詞節＋複雑主語）での前置位置 |
| 失敗の型 | L 型（主語内の Aux）、O 型（副詞節・補文内の Aux）。過少一般化（C 規則）は今回の DSL では表現しない |
| 費用 | プログラムのトークン数。データ費用は整合（0/∞）として扱う。（確率的な誤りを許す版は未検討） |

**注意**：構文木を与えることは、依頼書 §5.3 の「強い情報」にあたる。今回の結果は「構造を表現できる学習者が、どの規則を選ぶか」に限られ、構造そのものの学習（B2・B3）は扱っていない。

## 3. 符号

- 一様符号：トークン 1 個 = 1 単位。DSL ごとに固定し、結果を見る前に `08` §0 で commit（e8dfd55）。
- 符号への依存（O2）：D1 の結論は c(DAUGHTER) + c(Aux) < c(AFTER) + c(Adv) + c(FIRST) のとき、かつそのときに限って保たれる（3 トークン以上の他の整合規則はすべて同じ不等式で比較される）。費用を変えた再実行はしていない（解析で十分なため）。

## 4. 共有の符号

共有（C3）：疑問文と付加疑問で一つのプログラムを使い、費用は 1 回だけ数える。非共有（C4）：二つのプログラムを別々に最小化し、費用は和。共有ポインタの費用は 0 として数えた（共有を有利にする方向。ただし結論は「どの規則が最小か」で、ポインタ費用は順位を変えない）。

---

<!-- file: 05_OBSTRUCTIONS.md -->
# 05 既知の障壁（O1–O4）と P★★ の反例

## O1. 安価な上書き（cheap override）[PROVED IN THIS RUN]

**Setting.** A rule language ℒ with a prefix-free cost |·| and semantics ⟦p⟧ : X → Y (X = source sentences with the learner's parse, Y = output, e.g. the selected auxiliary position). A learner's total description is |G| + Σ_c |p_c| + (data cost given the model), where G is a grammar shared by all constructions and p_c the rule of construction c. Training inputs T ⊆ X; diagnostic region D ⊆ X with D ∩ T = ∅.

**Lemma O1.0 (shared-component cancellation).** If two models M = (G, (p_c)) and M′ = (G, (p′_c)) differ only in the rule of the target construction t, and ⟦p_t⟧ = ⟦p′_t⟧ on T_t, then the total descriptions of all training data (all constructions) differ exactly by |p′_t| − |p_t|.
*Proof.* G and every p_c (c ≠ t) are identical, so their costs and the data costs of every other construction coincide; the data cost of construction t depends only on the predictions on T_t, which coincide. ∎

**Theorem M (bounded margin).** Suppose ℒ has a conditional constructor with |if(r, q, p)| ≤ |r| + |q| + |p| + c_if for predicate programs r. Let p_H compute τ_H and let R ⊆ D be decided by some r with R ≠ ∅, and q any rule with ⟦q⟧ ≠ τ_H on R. Then if(r, q, p_H) is consistent with every training set disjoint from R, deviates from τ_H on R, and
  min{|p| : p consistent with T, ⟦p⟧ ≠ τ_H somewhere} − min{|p| : ⟦p⟧ = τ_H} ≤ |r| + |q| + c_if.
*Proof.* ⟦if(r,q,p_H)⟧ = τ_H off R ⊇ T-compatible region and = ⟦q⟧ on R. Apply the size bound and Lemma O1.0. ∎

**Corollaries.**
- (M1) **Ω(n) の MDL ギャップは不可能**：D と q（たとえば「主語が助動詞を含む」と「最初の助動詞」）が n に依存しない費用で書けるなら、すべての誤汎化に対する優位は定数 |r| + |q| + c_if 以下。補助構文のデータは Lemma O1.0 によりこの差に**一切寄与しない**。
- (M2) **表面条件だけで切り替えられる**：𝔉 では D = 「3 語目が who」（主語関係節が必ず who で始まるので）。有限状態の述語 1 個で悪い切替ができる。
- (M3) **差が増えるのは直接例のときだけ**：訓練が D の一部 S を含むと、R は S を避けねばならない。S が「深さ ≤ d の複雑主語」なら R = 「深さ > d」が使え、費用は d の符号長（例えば Elias γ で 2⌊log₂ d⌋ + 1）。よって差は高々 O(log d) で、直接例の**量**ではなく**経験の境界の記述量**で決まる。

**範囲**：上界は一般。下界（差がちょうどこの量になること）は言語に依存し、`06` の DSL では正確に計算した（定理 D の差はちょうど 1 トークン、上書きプログラム `IF CX FIRST DAUGHTER Aux` は 5 トークンで最良の逸脱ではない）。

## O2. 符号依存性 [PROVED IN THIS RUN, DSL 内]

`06` 定理 D の結論は、トークン費用 c(·) について次の閾値で反転する：
- DSL_dom で H が唯一の最小になる ⇔ c(DAUGHTER) + c(Aux) < min{ c(AFTER) + c(Adv) + c(FIRST), [他の 3 トークン以上の整合プログラムの費用] }。一様費用では 2 < 3。
- c(DAUGHTER) を大きくすれば（支配による指定を「高価な記法」にすれば）DSL_dom でも混合規則が選ばれ、線形型の誤りを予測する。

符号は結果を見てから選んでいない（`08` §0 に事前固定した一様費用）。それでも結論は符号の一つの特徴、すなわち**支配による指定が原始的か**に依存する。これは「符号を変えると何でも起きる」という一般論ではなく、反転を起こす符号の特徴を一つに特定したもの。

## O3. 尤度同一性 [PROVED（Lemma O1.0 の帰結）]

共有文法 G を共有する二つのモデルは、目標規則が訓練入力で一致する限り、全構文のデータに同じ尤度を与える。構文の数を増やしても、増えた構文が**目標規則の訓練入力の範囲を広げない**限り障壁は残る。観測分布が異なりうるのは、(i) 同じ位置指定規則を**共有する**別構文（付加疑問・否定・省略など）が複雑主語を含む場合、(ii) 目標構文自身の非診断データが別の規則を否定する場合（前置副詞節、補文述語）。(ii) が今回の主結果の入口（`06`）。

## O4. 合理的関数の近道 [部分的]

**Lemma O4.1 (outputs determine positions) [PROVED].** In 𝔉 and 𝔉⁺, for any declarative x and distinct Aux positions i ≠ j, front(x, i) ≠ front(x, j). Hence any function computing the correct question strings determines the main-Aux position.
*Proof.* If x = u a v a′ z with i, j the two positions, front(x, i) = a u v a′ z and front(x, j) = a′ u a v z. If a ≠ a′ the first letters differ. If a = a′, equality forces u v a z = u a v z, i.e. v a = a v, so v ∈ a*; but in 𝔉⁺ two auxiliaries are never adjacent and any factor between them contains a non-Aux token. ∎

**未解決**：正則分離（主節位置に印をつけた語と他の位置に印をつけた語を、約束領域 L(S) 上で正則言語が分離できるか）。局所窓の族は Round 2 命題 W で排除済み。Lemma O4.1 は「出力の正しさ ⇒ 位置の決定」を与えるが、二方向変換器の**グラフ**は有理関係とは限らないため、「正則関数が正しい ⇒ 正則分離器が存在」は直ちには従わない（O4 の注意どおり）。今回は主張しない。

## P★★ の反例案の検査 [COUNTEREXAMPLE（受理）]

ChatGPT 案：新語 z と W → NP | z を導入し、NP の外部使用位置（主語・目的語・目的語関係節の主語）をすべて W に置換し、NP → NP RC など内部は NP のまま。
- 錨づけ：Y₀ = {the N} の出現は依然 NP 節点（NP は W の娘）→ 保存。
- 外装（補文・等位）：変化なし → 保存。
- 分離 φ：φ(z) = 0 とすれば保存。
- しかし z は Y₀ の全外部文脈を満たすので z ∈ C†、z ∉ L(NP)。よって P★★(iii) の「C† = L(N)」は偽。正しくは C† は**分布的に最大の範疇**（ここでは L(W)）を与える。

結論：著者が選んだ非終端記号と分布的範疇は同一視できない。定理 A（𝔉 に固定）は影響を受けないが、一般化するなら N を「Ctx(Y₀) の Galois 閉包」として定義し直す必要がある。今回はこれ以上追わない（依頼書 §1.4）。

---

<!-- file: 06_EMERGENCE_THEOREMS.md -->
# 06 創発の定理：位置指定の二分法（主結果）

## 0. 結論

- 単純主語の疑問文だけでは、どんな位置指定言語でも最短規則は `FIRST`（線形規則 L）か `LAST` になる。
- **前置副詞節つきの疑問文**（"If it's hot, won't it burn you?"）が `FIRST` を、**補文述語の疑問文**（"Do you think he was climbing into bed?"）が `LAST` を否定する。どちらも**複雑主語を含まない非診断データ**で、子ども向け発話にそれぞれ約 150 件・約 6,800 件ある（`03`）。複雑主語の決定的な極性疑問文は 2 件だった。
- この二種の証拠があるとき、最短の整合規則は**位置指定の原始操作**で決まる。
  - **支配**（「S の娘の Aux」）が原始的な言語では、`DAUGHTER Aux` = 主節規則 H が唯一の最短規則。全深さ・未知語彙で正しい。
  - **線形順序**（「範疇 c を飛ばしてから最初の Aux」）しかない言語では、`AFTER Adv FIRST`（副詞節は構造的に飛ばすが、主語の中は線形）が唯一の最短規則で、**複雑主語のすべてで線形型の誤り**を予測する。
- どちらの場合も H と最良の逸脱の差は定数（一様符号で 1 トークン）であり、定理 M の上界と整合する。

したがって構造依存性は二層に分かれる。
- **構造感受性**（何らかの構成素を参照すること）は、頻繁な非診断データによって**強制**される。
- **一様な支配による参照**（主語の内部にも同じ構造関係を使うこと）は、**支配を原始とする表現**という事前の選択によって決まる。

## 1. 定義（English）

World 𝔉⁺ (`08` §0.1): S → (Adv)? NP Aux VP, Adv → (if | when) S₀ ",", S₀ → NP Aux VP; NP, RC, VP as in 𝔉 (subject/object relatives with centre embedding, clausal complements Vc that S₀); Aux ∈ {can, will}. Every S has exactly one Aux daughter; τ_H(x) = the position of that Aux.

Locate-rule programs over the learner's parse of x (root children k₁ … k_m):
`FIRST` / `LAST` = leftmost / rightmost Aux token in the remaining span; `AFTER c r` = if the first remaining root child has category c, drop it, then run r; `DAUGHTER l` = the remaining root child of category l (defined only if l = Aux); `IF CX r₁ r₂` = r₁ if the subject NP contains an Aux, else r₂. Categories c ∈ {Adv, NP, RC}, labels l ∈ {Aux, NP, VP, Adv}.
DSL_dom = all constructors; DSL_seq = all but `DAUGHTER`. Cost = number of tokens (uniform code, fixed in advance).

Training conditions (no question with a complex main subject):
(a) some simple-subject question with a fronted adverbial whose clause contains an Aux;
(b) some simple-subject question whose predicate is a clausal complement containing an Aux;
(c) [optional] one item of complex-main-subject operator evidence (a diagnostic question, or a complex-subject tag under a locate rule shared by Q and TAG).
A program is T-consistent if it selects the fronted (resp. tag-copied) Aux on every training item.

## 2. 定理 D [PROVED IN THIS RUN]

**Theorem D (addressing dichotomy).** Let T contain items of types (a) and (b) and otherwise only simple-subject questions.
(D1) In DSL_dom, `DAUGHTER Aux` (2 tokens) is the unique minimum-cost T-consistent program, and ⟦DAUGHTER Aux⟧ = τ_H on all of 𝔉⁺ (every depth, every lexical item, with or without adverbials). The cheapest T-consistent program that deviates from τ_H somewhere has exactly 3 tokens (`AFTER Adv FIRST`).
(D2) In DSL_seq, `AFTER Adv FIRST` (3 tokens) is the unique minimum-cost T-consistent program; on every sentence whose main subject contains an Aux it selects the leftmost Aux inside the subject. The cheapest program computing τ_H on all of 𝔉⁺ has 5 tokens (`AFTER Adv AFTER NP FIRST`).
(D3) If T also contains an item of type (c) (with a simple predicate and no adverbial), then in DSL_dom the minimum is still `DAUGHTER Aux` and the cheapest consistent deviator has ≥ 4 tokens; in DSL_seq no program with ≤ 4 tokens is T-consistent, and the 5-token minimizers include `AFTER Adv AFTER NP FIRST` (= τ_H) and `AFTER NP AFTER Adv FIRST`, which errs exactly on sentences with both a fronted adverbial and a complex subject.
(D4) Without (a), `FIRST` (1 token) is T-consistent in both languages; without (b), `LAST` (1 token) is. Hence neither condition can be dropped from (D1).

*Proof.* Programs of ≤ 2 tokens are `FIRST`, `LAST` and (in DSL_dom) `DAUGHTER l`. On an (a)-item `FIRST` selects the Aux inside the adverbial clause, which precedes the main Aux. On a (b)-item `LAST` selects the Aux inside the complement, which follows it. `DAUGHTER l` with l ≠ Aux selects no Aux. `DAUGHTER Aux` selects the unique Aux daughter of S, which is the main Aux by the grammar, on every sentence of 𝔉⁺. `AFTER` needs ≥ 3 tokens and `IF` needs ≥ 4. This proves the first part of (D1).
Three-token programs are `AFTER c r` with r ∈ {FIRST, LAST}. `AFTER Adv FIRST`: after dropping a fronted adverbial (if any), the remaining span starts with the main subject; if the subject is simple it contains no Aux, so `FIRST` returns the main Aux. Hence it is consistent with every simple-subject item. If the subject contains an Aux, that Aux precedes the main Aux and is returned. `AFTER Adv LAST`, `AFTER NP LAST` and `AFTER RC LAST` fail on a (b)-item (the complement's Aux is last). `AFTER NP FIRST` fails on an (a)-item, since the first root child is Adv, nothing is dropped, and `FIRST` returns the adverbial's Aux. `AFTER RC FIRST` equals `FIRST`, because no root child is an RC. This gives (D2)'s first part and the 3-token deviator in (D1).
In DSL_seq, the 4-token programs are `IF CX r₁ r₂` with r_i ∈ {FIRST, LAST}. None computes τ_H: simple subjects with complements make `LAST` wrong, and simple subjects with adverbials make `FIRST` wrong. `AFTER Adv AFTER NP FIRST` drops the adverbial and then the subject, so `FIRST` returns the main Aux. This proves (D2).
For (D3), a (c)-item refutes `AFTER Adv FIRST`. Both 4-token `IF` programs fail on an (a)- or (b)-item: `IF CX LAST FIRST` returns `FIRST` on the simple-subject (a)-item, and `IF CX FIRST LAST` returns `LAST` on the (b)-item. `AFTER NP AFTER Adv FIRST` passes every training item. It drops the subject when it comes first, or else the adverbial; then `FIRST` returns the main Aux whenever the remaining subject is simple. With an adverbial and a complex subject, it drops only the adverbial and returns an Aux inside the subject. (D4) is immediate. ∎

計算機確認（`code/exp_dsl.py`、7 トークン以下の全プログラム：DSL_dom 364 個、DSL_seq 136 個）：上記のすべてが成り立ち、さらに C3・C7 では DSL_dom の最良の逸脱が 5 トークン（差 3）であることを確認。テスト 150 文（深さ 2、中央埋め込み、未知名詞 dog、前置副詞節＋複雑主語）で、`DAUGHTER Aux` は 150/150 H、`AFTER Adv FIRST` は 0/150 H（150 件すべて主語内の助動詞を選ぶ）。

## 3. 共有による反証の移送 [PROVED IN THIS RUN]

**Proposition S (transfer of refutations).** Let constructions c = 1..k (questions, tags, …) use locate rules. With a **shared** rule, the conclusion of (D1) holds as soon as the union of the k training sets contains an (a)-item and a (b)-item. With **independent** rules, it holds for construction c only if c's own training set contains both. Under i.i.d. sampling with per-utterance rates α_c, β_c of (a)- and (b)-items in construction c, the expected waiting time is at most 1/Σ_c α_c + 1/Σ_c β_c for the shared learner, while the independent learner needs every c to see both. For c this takes at least max(1/α_c, 1/β_c) in expectation, which is unbounded as α_c → 0.
*Proof.* Consistency for a shared rule is consistency with the union of the training sets, and the proof of (D1) uses only the existence of the two items. The waiting-time bounds are those of geometric variables: the first (a)-item in the union arrives at rate Σ_c α_c. ∎

これが今回の「構文横断的移送」の正確な形である。移送されるのは診断の答えではなく、**競合規則を否定する証拠**である。付加疑問・否定・省略など同じ位置指定を共有する構文の前置副詞節・補文の例が、疑問文の規則選択に効く。

## 4. 定理 D が言っていること・いないこと

- 言っていること：一般的な圧縮原理（一様符号の MDL）は、表現が支配を原始とする限り、複雑主語の直接例なしに H を選ぶ。そのために必要なデータは非診断的で、実際の子ども向け発話に十分ある（`03`）。
- 言っていないこと：支配による指定が原始的であることそのものは、データから導かれていない（D2 が反例）。差は定数で、符号の閾値を越えれば反転する（O2）。DSL は小さく、自然言語の規則言語のすべてを代表しない。学習者が文法 G（S の娘構造）を正しく得ていることを前提にしている（その部分は Round 2 の範疇の問題）。

## 5. 失敗したルート [FAILED ROUTE]

**「定理 F」（局所窓の規則は訓練データだけで否定される）**：当初、幅 w の局所窓で Aux を選ぶ規則（Round 2 命題 W の族）は、(a)・(b) の非診断データだけで否定できると予想した。誤り：w ≥ 3 では「(文頭|,) the N *」のような窓が単純主語の訓練データすべてと整合する（前置副詞節の後ろのコンマも窓に入る）。局所窓を否定するのは複雑主語の例（Round 2 命題 W）であり、非診断データではない。この予想は取り下げた。O4 の正則関数一般の問題は未解決のまま。

---

<!-- file: 07_QUANTITATIVE_BOUNDS.md -->
# 07 定量的な境界

## 1. 符号長の差（MDL マージン）

| 量 | 値 | 根拠 |
|---|---|---|
| 一般の上界（安価な上書き） | Δ ≤ \|r\| + \|q\| + c_if | 定理 M [PROVED] |
| 直接例が深さ ≤ d まであるときの上界 | Δ ≤ \|q\| + c_if + O(log d) | 系 M3 [PROVED] |
| DSL_dom、データ (a)+(b) | Δ = 1 トークン（正確） | 定理 D1 [PROVED] |
| DSL_dom、データ (a)+(b)+(c) | Δ ≥ 2（全列挙では 3） | 定理 D3 [PROVED] ／ 全列挙 [EXPERIMENT] |
| DSL_seq、データ (a)+(b) | Δ = −2（混合規則が勝つ） | 定理 D2 [PROVED] |
| DSL_seq、データ (a)+(b)+(c) | Δ = 0（同点） | 定理 D3 [PROVED] |

**否定的な結論 [PROVED]**：表面的な述語 r と誤りの規則 q が定数費用で書ける表現言語では、どんな補助データを加えても、目標規則の誤汎化に対する MDL の差は O(1) を超えない（Lemma O1.0）。差が増えるのは、診断領域の一部を直接観測したときだけで、それも経験の境界の記述量 O(log d) にとどまる。依頼書 E1 の「Δ(n) → ∞」は、この枠組みでは**原理的に達成できない**。

## 2. 標本量：必要な証拠を見るまでの待ち時間

大人の極性・wh 倒置疑問 1 件あたりの率（`03`、精度補正後、点推定）：
- α（前置副詞節つき疑問）≈ 170 / 91,079 ≈ 1.9 × 10⁻³
- β（補文に定形 Aux がある疑問）≈ 4,000 / 91,079 ≈ 4.4 × 10⁻²（極性のみ 4,000 / 57,732 ≈ 6.9 × 10⁻² — 分母の取り方で変わる。ここでは全疑問を分母にして保守的に取る）
- γ_Q（決定的な極性疑問）≈ 2 / 91,079 ≈ 2.2 × 10⁻⁵
- γ_T（決定的な付加疑問）≈ 18 / 26,635 ≈ 6.8 × 10⁻⁴（付加疑問 1 件あたり）

**命題 W1 [PROVED（独立同分布の仮定の下で）]**：N 件の疑問を独立に観測した学習者が (a)・(b) を少なくとも 1 件ずつ観測する確率は 1 − (1−α)^N − (1−β)^N + (1−α−β)^N。
数値（上の点推定）：N = 500 で 0.61、N = 1,000 で 0.85、N = 2,500 で 0.99。対して決定的な極性疑問を 1 件でも観測する確率は N = 2,500 で 1 − (1−γ_Q)^N ≈ 0.054。

**解釈**：定理 D1 の前提は、決定的な例より**約 2 桁少ない観測量**で満たされる（期待待ち時間 1/α ≈ 530 疑問 対 1/γ_Q ≈ 45,000 疑問）。ただし発話は独立ではなく（話者・場面のクラスタ）、率の区間も広い（`03`）。この数値は桁の目安であり、子どもの実際の経験量の主張ではない。

## 3. 共有の利得（命題 S の定量版）[PROVED]

k 個の構文が同じ位置指定を使い、構文 c の (a) 型の率を α_c とする。
- 共有学習者：(a) 型を初めて見るまでの期待待ち時間 = 1 / Σ_c α_c。
- 独立学習者（全構文が正しく汎化するには全 c が自前の (a) 型を必要とする）：期待待ち時間 = E[max_c G_c]（G_c は率 α_c の幾何分布）≥ max_c 1/α_c。
- 率が等しい（α_c = α）とき、比は E[max] / (1/(kα)) ≈ k · H_k ≈ k ln k。

よって**共有の利得は構文数 k の多項式（≈ k ln k）で、指数的ではない**。また最小の α_c がほぼ 0 の構文（たとえば付加疑問内の前置副詞節）では、独立学習者の待ち時間は事実上無限になる。これは指数分離ではなく、**構文ごとの率の差**の効果である。

## 4. 実データでの共有の効果

DSL_seq（線形順序のみ）で H が少なくとも同点最小になるには (c) 型（複雑主語の操作例）が必要（D3）。疑問文だけなら γ_Q ≈ 2.2 × 10⁻⁵／疑問、付加疑問を共有すれば決定的な付加疑問を加えて、大人の発話あたり（2 + 18）/ 549,010 ≈ 3.6 × 10⁻⁵ 対 2 / 549,010 ≈ 3.6 × 10⁻⁶：**約 10 倍**。共有は実データで 1 桁の差を生むが、DSL_dom なら (c) は不要。

## 5. 達成しなかったこと

- 指数対多項式の分離：達成していない。定理 M により、表面述語で切り替えられる仮説クラスでは MDL の差は O(1)。標本量の分離は率の比（約 2 桁）にとどまる。
- 学習器に依存しない下界：主張しない。上の待ち時間は「定理 D の前提が満たされるまで」の量で、別の学習器の下界ではない。

---

<!-- file: 08_EXPERIMENTS.md -->
# 08 計算実験

## 0. 事前固定（実行前に commit。研究内部の事前固定であって外部の事前登録ではない）

### 0.1 世界 𝔉⁺

Round 2 の 𝔉 に、前置副詞節と付加疑問を加える。助動詞は 2 種（can, will）。前置副詞節を使う理由は、付加疑問が助動詞の種類で位置を明かせるようにするため。
```
U   → S
S   → (Adv ,)? NP Aux VP          Adv → if S0 | when S0      S0 → NP Aux VP（副詞節内部、前置副詞節なし）
NP  → the N | NP RC               RC → who Aux VP | who NP Aux Vt
VP  → Vi | Vt NP | Vc that S0
構文：DECL = S；Q = 前置（S の主節助動詞を先頭へ、前置副詞節があればその後ろへ）；TAG = S , Aux' n't he ?（Aux' = 主節助動詞）
```

### 0.2 位置指定規則の言語（どの助動詞を前置／付加疑問で写すか）

構文木（学習者自身の文法 G1 型の解析。正解の主節位置は与えない）の上の記号列プログラム。トークン：
- `FIRST`：文の最初の Aux。`LAST`：最後の Aux。
- `AFTER c r`：根 S の子を左から見て、先頭の子の範疇が c ならそれを飛ばし、残りに r を適用（線形順序＝precedence に基づく指定）。c ∈ {Adv, NP, RC}。
- `DAUGHTER l`：根 S の娘で範疇 l のもの（支配関係＝dominance に基づく指定）。l ∈ {Aux, NP, VP, Adv}。
- `IF CX r1 r2`：主語 NP が Aux を含むなら r1、さもなければ r2（安価な上書き O1 の型）。

二つの DSL：**DSL_dom** = 全トークン、**DSL_seq** = `DAUGHTER` なし。費用は**一様**：プログラムのトークン数（各 DSL 内で比較するので、トークンあたりのビット数は順位に影響しない）。結果を見てから費用を変えない。費用の頑健性は別に解析的に述べる（06）。

### 0.3 条件（依頼書 §8.1 に対応）

| 条件 | 学習データ（すべて診断例なし。ただし C7 を除く） |
|---|---|
| C1 目標のみ | 単純主語の極性疑問文 |
| C2a ＋前置副詞節 | C1 ＋ 前置副詞節つき単純主語の疑問文 |
| C2b ＋補文述語 | C1 ＋ 補文を述語にもつ単純主語の疑問文 |
| C2c ＋付加疑問（単純主語） | C1 ＋ 単純主語の付加疑問 |
| C2d ＋複雑主語の平叙文 | C1 ＋ 複雑主語の平叙文（位置指定には情報を持たない対照） |
| C3 全補助 | C1 ＋ C2a ＋ C2b ＋ C2c ＋ 複雑主語の付加疑問（共有の位置指定） |
| C4 共有の破壊 | C3 と同じデータだが、付加疑問の規則を疑問文と別に選ぶ（共有なし） |
| C5 無関連データ | C1 ＋ 同数の単純主語疑問文の追加 |
| C6 oracle | 正解規則を与える（上限） |
| C7 診断例少数 | C1 ＋ C2a ＋ C2b ＋ 複雑主語の極性疑問文 1 例 |

### 0.4 評価指標

各 DSL・各条件で：トークン数 ≤ 7 の全プログラムを列挙し、学習データと整合するものの最小費用、最小費用の規則の集合（同点はすべて）、それらの診断領域（複雑主語：主語関係節・目的語関係節・中央埋め込み、未知名詞 dog、前置副詞節＋複雑主語）での予測を H／L 型（主語内の助動詞）／その他に分類、H を予測する最良規則と H 以外を予測する最良規則の費用差（マージン）。

## 1. 結果 [EXPERIMENT ONLY；ただし表の各行は 06 定理 D で証明済み]

実行：`python3 code/exp_dsl.py > code/exp_dsl_output.txt`（決定的な全列挙なので乱数シードはない）。訓練プール：単純主語の疑問 12、前置副詞節つき疑問 32、補文述語の疑問 24、単純主語の付加疑問 12、複雑主語の平叙文 24、複雑主語の付加疑問 5、複雑主語の疑問 1。テスト 150 文（深さ 2 の関係節、中央埋め込み、訓練にない名詞 dog、前置副詞節＋複雑主語を含む；すべて主語に Aux を含む）。列挙：DSL_dom 364 個、DSL_seq 136 個（≤ 7 トークン）。

H/L/O = テスト 150 文で主節 Aux を選んだ数／主語内の Aux を選んだ数／その他（副詞節内など）。マージン = (H 以外を予測する最良の整合規則の費用) − (H を予測する最良の整合規則の費用)。正なら H が勝つ。

| 条件 | DSL_dom 最小規則（H/L/O） | 差 | DSL_seq 最小規則（H/L/O） | 差 |
|---|---|---:|---|---:|
| C1 目標のみ | FIRST (0/120/30), LAST (110/0/40) 同点 | −1 | 同左 | −4 |
| C2a ＋前置副詞節 | LAST | −1 | LAST | −4 |
| C2b ＋補文述語 | FIRST | −1 | FIRST | −4 |
| **C2a＋b** | **DAUGHTER Aux (150/0/0)** | **+1** | **AFTER Adv FIRST (0/150/0)** | **−2** |
| C2c ＋単純な付加疑問 | FIRST, LAST | −1 | FIRST, LAST | −4 |
| C2d ＋複雑主語の平叙文 | FIRST, LAST | −1 | FIRST, LAST | −4 |
| C3 全補助（共有） | DAUGHTER Aux | +3 | AFTER Adv AFTER NP FIRST (150/0/0) と AFTER NP AFTER Adv FIRST (120/30/0) 同点 | 0 |
| C4 共有を破壊 | DAUGHTER Aux | +1 | AFTER Adv FIRST | −2 |
| C5 無関連データ | FIRST, LAST | −1 | FIRST, LAST | −4 |
| C6 oracle | H（定義により） | — | H | — |
| C7 診断例 1 | DAUGHTER Aux | +3 | C3 と同じ 2 規則が同点 | 0 |

## 2. 読み方

1. **どちらの言語でも、補助データの「種類」が効き、「量」は効かない**。C5（無関連データの追加）は C1 と同じ。C2d（複雑主語の平叙文）も位置指定には情報を持たないので変化がない（O3：尤度同一性）。
2. **前置副詞節と補文述語は一つずつでは効かず、両方そろうと効く**（定理 D4）。
3. **両方そろったときの結論は表現で決まる**（定理 D1/D2）。支配を原始とする DSL_dom では H、線形順序だけの DSL_seq では「副詞節は飛ばすが主語の中は線形」の混合規則となり、テストの全 150 文で線形型の誤りを出す。
4. **共有の効果**：DSL_seq では複雑主語の付加疑問（実データで約 18 件、`03`）を疑問文と共有して初めて H が同点最小に入る（C3 対 C4）。DSL_dom では共有が差を 1 から 3 に広げるだけ。
5. **差はつねに定数**（+1 または +3）。定理 M（O1）と整合する。

## 3. 漏洩と限界の検査

- テストの文は訓練プールと重ならない（テストはすべて複雑主語。訓練の複雑主語は C3/C7 の付加疑問 5 文と疑問 1 文だけで、深さ 1、名詞 dog なし）。
- 学習者は**構文木（S の娘の範疇）を与えられている**。これは依頼書 §5.2 の D（oracle 構造）に近い設定で、**規則の選択**だけを調べている。木を文字列から推定する部分は Round 2（定理 A は NP のみ）以外では扱っていない。
- 標本量・シードの変化：結果は訓練に (a)・(b)・(c) 型が**少なくとも 1 例ずつあるかどうか**だけで決まる（定理 D の証明）ので、標本量への依存は `07` で解析的に扱う。複数シードの実行は意味がないため行っていない。
- ニューラルモデルは使っていない。

---

<!-- file: 09_LINGUISTIC_PREDICTIONS.md -->
# 09 言語学への帰結と独立した予測

すべて**将来の検証のための予測**。人間の実験は行っていない。合成データの結果から子どもの学習機構を断定しない。

## P1 証拠の種類の予測（定理 D4）[PROVED（DSL 内）→ 経験的予測]

前置規則の選択に効くのは**前置副詞節つきの疑問**と**補文述語の疑問**という二種の非診断データで、どちらか一方だけでは足りない。
- 片方が欠けた入力では、学習者は FIRST（(a) が欠けた場合）または LAST（(b) が欠けた場合）を選ぶ。
- 補助データの**総量**、語彙頻度、複雑主語の平叙文の量（C2d、C5）は効かない。
- Perfors らの予測（階層文法の型の総量で決まる）との違い：彼らの枠組みでは**疑問文以外も含む文法全体の型の量**が効く。こちらは疑問文の中の**特定の二種**だけが効く。

検証計画（人工言語、計画のみ）：単純主語の疑問に加え、(a) だけ、(b) だけ、両方、無関連データを与える 4 群。テストは複雑主語の疑問。倫理審査・同意が必要で、今回は実施しない。

## P2 誤りの型の予測（定理 D2）[PROVED（DSL 内）→ 経験的予測]

線形順序だけで指定する学習者は、(a)・(b) を見ても「副詞節は飛ばすが主語の中は線形」の規則を選び、
- 複雑主語の疑問ではすべて主語内の助動詞を前置する（"Is the boy who smiling can swim?" 型）、
- しかし前置副詞節つきの疑問では正しく前置する。

このように誤りが選択的に出ることが、単純な線形規則（FIRST）と区別できる診断になる。ニューラル系列モデルの結果（Yedetore ら 2023：子ども向け発話で訓練すると線形規則に近い）がこの型か FIRST 型かは、副詞節＋単純主語の疑問を評価すれば区別できる。これは既存の実験を延長すれば検証できる。

子どもの誤りについて：Crain & Nakayama (1987) は線形規則の誤りを報告していない（一般に知られた結果。本文は今回未確認）。もし子どもが P2 の型を示さないなら、DSL_seq 型の学習者は子どものモデルとして棄却される。

## P3 付加疑問の役割（命題 S と実測）[CONDITIONAL]

決定的な例は、極性疑問では大人の発話 549,010 件中 2 件だが、付加疑問では 18 件ある（`03`）。付加疑問と疑問文が**同じ位置指定**を使うなら（命題 S）、決定的な証拠は約 10 倍に増える。予測：
- 線形の指定しか持たない学習者では、付加疑問の習得が疑問文の汎化に先立つか同時である。
- 支配の指定を持つ学習者では、付加疑問は不要（D1）。

付加疑問の習得時期は英語でも遅いとされ、方言差も大きい（文献未確認 [UNVERIFIED]）。P3 は DSL_seq 型の学習者を救う経路としては弱い可能性がある。

## P4 英語以外への一般化 [CONJECTURE]

定理 D の構造は「主節の要素の左右に、同種の要素を含む構成素が置かれうる」ことだけを使う。前置副詞節と補文が FIRST と LAST をそれぞれ否定する。主要部末尾の言語や、助動詞前置がない言語では、対応する二種の証拠が何かを文法記述から先に確認する必要がある（未着手）。

## 何を説明しないか

- 子どもがなぜ構文木を持つか（B2・B3）。
- 支配による指定が原始的であること（B1u）。これは今回、データからは導けないことが証明された（D2 が反例）。
- C 規則（複雑主語の疑問を避ける）との区別。

---

<!-- file: 10_ADVERSARIAL_AUDIT.md -->
# 10 敵対的監査

同じモデル・同じセッションによる自己監査であり、**独立した査読ではない**。

## 数学者の観点

1. **DAUGHTER Aux は τ_H そのものではないか（正解の埋め込み）**。指摘は正しい。DSL_dom では H が 2 トークンで書ける。定理 D1 の内容は「H が書ける」ことではなく、(i) FIRST・LAST（1 トークン）が**データで**否定されること、(ii) 次に安い逸脱が 3 トークンで差が 1 であること、(iii) DSL_seq では同じデータで混合規則が勝つこと、の三点。(iii) により、H の選択が表現の事前選択に依存することは**証明された事実**であり、隠していない。
2. **DSL の閉包**。`AFTER` は根の先頭の子を一つ飛ばすだけ。「任意個飛ばす」「範疇の集合を飛ばす」を加えると、DSL_seq でも H を短く書けるかもしれない（例：`SKIPALL {Adv,NP} FIRST`）。検査：`SKIPALL Adv NP FIRST`（4 トークン）を加えると H は 4 トークンで書けるが、`AFTER Adv FIRST`（3 トークン）がなお唯一の最小で、D2 の結論は保たれる（差 −1）。一般に、線形の指定で H を書くには主語を飛ばす指示（NP への言及）が要り、それを省いた規則が (a)・(b) と整合するので、NP への言及が正の費用を持つ限り混合規則が勝つ。ただしこれは原始操作の追加一つを検査したにすぎず、定理 D は**この DSL について**のもの。一般の規則クラスへの拡張が次回の課題（`12`）。
3. **全列挙の範囲**。≤ 7 トークン。D1・D2 の証明は ≤ 5 トークンで完結し、より長いプログラムは費用が大きいので最小性に影響しない（列挙の打ち切りは結論に影響しない）。
4. **符号の閾値**（O2）は一つの不等式で、証明は完全。ただし一様符号が「自然」である根拠は弱い。
5. **定理 M の下界**。上界だけが一般。下界は DSL ごと。

## 理論言語学者の観点

6. **構文木を与えている**。最大の弱点。学習者が S の娘構造をどう得るかを扱っていない。Round 2 定理 A は NP だけ。
7. **前置副詞節の疑問は本当に「非診断的」か**。複雑主語を含まないので H/L の区別に直接は関わらない。しかし「主節の Aux」という概念を例示している点で、間接的な構造の証拠であることは否定しない。今回の主張は「決定的な例でなくても、ありふれた二種のデータで足りる」ということ。
8. **wh 疑問を含めた数**。(a) の 170 件の大半は wh 疑問（極性は 84 件、精度補正で約 63 件）。極性と wh で位置指定を共有するという仮定が要る。
9. **藁人形化**。Perfors らは変換を主張していない。今回の比較は「彼らの枠組みが答えていない問い」に答えるもので、彼らの誤りを示すものではない。
10. **自然言語の曖昧性・意味・処理**。扱っていない。

## 学習理論の観点

11. **訓練分布と診断分布の違い**。PAC 保証は流用していない。結論は「最小費用の整合規則が何か」で、分布に依存しない（訓練に各型が少なくとも 1 例あれば成り立つ）。待ち時間（`07`）だけが分布に依存し、独立同分布を仮定している（実データはクラスタ）。
12. **共有の候補世界を定義で有利にしていないか**。C3 の共有ポインタ費用 0 は有利な扱い。ただし順位には影響しない。
13. **学習器依存の下界を全学習器に一般化していないか**。していない。定理 D は MDL 学習器（一様符号、この DSL）についてのもの。

## 新規性・再現性

14. ラベル：定理 M・D・命題 S・補題 O4.1 は [PROVED IN THIS RUN]。いずれも初等的で、証明は短い。「大定理」とは呼ばない。
15. コード：`exp_dsl.py`・`data_audit.py`（silver・gold）・`comp_audit.py`・`tag_audit.py`・`recall_scan.py` を再実行し、保存した出力と完全に一致することを `diff` で確認（このセッション内）。`recall_narrow_output.txt` はシェル上の一時的な絞り込み検索の出力で、スクリプトとして保存していない（再現性の欠陥）。
16. 実データの手作業判定は 1 名（Claude）。判定基準は `03` に記した。再現には第三者の判定が必要。
17. 文献：Perfors らの本文全体、Crain & Nakayama、Legate & Yang の本文は未読。新規性の主張は「今回の検索で見つからなかった」水準。

## 監査の結論

主結果（定理 D）は正しいが**小さい**。価値は、(i) 必要なバイアスを一つの原始操作（支配による指定）に絞ったこと、(ii) そのバイアスが働くためのデータが実際に十分あることを測ったこと、(iii) O1 の下で差が定数であることを示したこと。一般の規則クラスへの拡張と、構文木の学習を除いた設定が、主張を強めるために不可欠。

---

<!-- file: 11_FINAL_DECISION.md -->
# 11 評価と判定

点数は主観評価であり、成功確率ではない。

## 1. 採点

| 評価項目 | 配点 | (1) 証明済みのみ | (2) 旗艦（`12` の命題）が成功した場合 | (3) 継続の妥当性 |
|---|---:|---:|---:|---:|
| 刺激の貧困の根本問題への回答 | 30 | 16 | 21 | 18 |
| 実際の言語現象への説明力・検証可能性 | 25 | 15 | 17 | 15 |
| 数学的定理の強さ・一般性 | 20 | 7 | 13 | 10 |
| 一次文献を踏まえた新規性 | 15 | 8 | 10 | 9 |
| 独立研究者と AI での実現可能性 | 10 | 8 | 7 | 8 |
| **合計** | 100 | **54** | **68** | **60** |

理由：
- (1) 根本問題：B1 を「データが強制する構造感受性（B1a）」と「表現が決める一様な支配参照（B1u）」に分け、後者がデータから導けないことを反例（D2）で示した。これは問いへの部分的だが明確な答え。ただし構文木を与えている。
- (1) 現象：決定的な例・二種の非診断データ・決定的な付加疑問を分母つきで実測し、選択的な誤りの予測（P2）を出した。
- (1) 数学：定理はすべて初等的で、規則言語は小さい。定理 M は一般だが短い。
- (1) 新規性：O1 を明示した変換規則の比較と、(a)+(b) の二種の証拠の特定は、今回の検索の範囲では先行研究に見当たらない。McCoy ら（2020）の実験結果とは形が同じで、こちらは証明と実測。
- (2) は「一般の木歩行規則クラスでの二分法」が成功した場合。DSL 依存の批判（監査 2）に答える。

## 2. 依頼書の旗艦との対応

| 旗艦 | 結果 |
|---|---|
| E1（Δ(n) > 0 の創発定理） | **増加する差の形では不可能**（定理 M：表面述語で切り替えられる仮説クラスでは差は O(1)）。定数差の形では DSL_dom で成立（D1、差 1）、DSL_seq で反例（D2） |
| E2（構文横断の分離） | 指数分離なし。共有の利得は待ち時間で ≈ k ln k（命題 S）、実データでは決定的な証拠が約 10 倍（付加疑問の共有） |
| E3（必要なバイアスの特徴付け） | **主な成果**。必要十分：(a)・(b) 型のデータがあり、かつ c(支配による指定) < c(線形の飛ばし＋FIRST)。DSL 内で証明 |

## 3. 判定：**条件付き GO（方向転換を含む）**

- GO の条件のうち、「正解埋め込みでない定理」は部分的（DSL_dom は H を短く書ける。ただし D2 の反例と符号閾値が非自明な部分）。「一次文献にないことを支持する調査」は満たす（実測）。「独立した言語学的予測」は満たす（P1, P2）。
- 方向転換：旗艦を E1（差が増える創発）から **E3（どのバイアスが必要で何が十分か）** に移す。E1 の増加する差は定理 M で否定されたので、追わない。
- 続ける理由：未証明の命題が一つに絞れる（`12`）。証明と反証のルートがはっきりしている（小さな木歩行オートマトンの全列挙と、線形の場合の反例）。
- NO-GO にしない理由：O1–O4 で崩れたのは「差が増える」という期待だけで、「必要なバイアスを特定する」という問いは生きている。

## 4. TCS #1 との比較

TCS #1（固定有限半群型付けによる CFL の分布学習）は、一般の言語クラスについての学習可能性定理で、数学的な一般性と完成度は今回より明らかに上。今回の成果は**数学としては TCS #1 に及ばない**（小さな DSL、初等的な証明）。一方で、言語学の問い（POS）に直接答える度合いは高く、実データの測定を伴う。独立した第二の代表的研究として TCS #1 と同等以上になるには、少なくとも (i) DSL 依存を除いた一般の規則クラスでの二分法、(ii) 構文木を与えない設定への拡張、のどちらかが必要。現時点では「同等以上」とは言えない。

---

<!-- file: 12_NEXT_PROMPT.md -->
# 12 次回に証明すべき唯一の命題

## 命題 D★（木歩行規則での位置指定二分法）

**設定。** 𝔉⁺ の文 x と、その（学習者が持つ）ラベル付き構文木 t(x)。位置指定規則は**決定性木歩行オートマトン**（DTWA）A：状態集合 Q、開始状態、動き {↑, ↓₁（最初の子）, →（次の兄弟）, ←, 停止して選択}、遷移は (状態, 節点ラベル, 子の位置の型) に依存。A が x で停止して選んだ葉が A(x)。費用 |A| = 遷移の数（固定の符号で）。

二つのクラス：
- **𝒯_dom**：遷移が節点ラベル（S, NP, VP, Aux, Adv, RC, 語）を読める DTWA。
- **𝒯_seq**：葉の列の上だけを動く二方向決定性有限オートマトン（2DFA）。各葉には自分の品詞と、**自分を閉じる構成素の範疇の列**（括弧の情報）が付く。つまり線形順序と局所的な括弧だけを見る。

**主張。** 任意の訓練集合 T ⊆ 𝔉⁺（極性疑問の対）について、T が (a) 型（前置副詞節、主語は単純）と (b) 型（補文に Aux、主語は単純）をそれぞれ少なくとも 1 例含み、主語に Aux を含む例を含まないとする。このとき：
1. 𝒯_dom の |A| 最小の T 整合オートマトンは、すべて 𝔉⁺ 全体で τ_H を計算する。
2. 𝒯_seq の |A| 最小の T 整合オートマトンは、ある N₀ 以上の深さの複雑主語をもつすべての x で τ_H(x) と異なる位置を選ぶ。
3. 1 と 2 の最小費用の差は 𝔉⁺ のパラメタ（語彙数、Aux の種類）に依存しない定数で、明示的に与えられる。

**仮定。** 構文木 t(x) は与えられる（Round 3 と同じ。次々回の課題として外す）。符号は遷移数で、事前に固定する。

**反例候補。**
- 𝒯_seq で「NP を閉じる括弧の直後の最初の Aux」を選ぶ小さな 2DFA。目的語関係節 "who the N can see" の内部でも NP の直後に Aux が来るので、中央埋め込みで誤るはず。しかし誤るのが「深さ ≥ N₀ のすべて」なのか「一部」なのかが主張 2 の急所。
- 𝒯_dom で「根から ↓₁ して → を Aux まで繰り返す」オートマトンが 2〜3 遷移で書けるか。書けるなら 1 は容易で、問題は 2 だけになる。
- 括弧の深さを有限まで数える 2DFA：深さ ≤ d の複雑主語では正しく、深さ > d で誤る。これは主張 2 を「十分深い」に限る理由で、O1 の系 M3 と同じ現象。

**第一手。** 遷移数 ≤ 8 の DTWA と 2DFA を 𝔉⁺ の小さな部分（深さ ≤ 2、語彙各 1–2）で全列挙し（SAT か幅優先）、最小の整合オートマトンとその汎化を表にする。その結果から主張 2 の N₀ と 3 の定数を予想し、証明に進む。列挙で主張が崩れたら、崩れた最小の反例を記録して主張を修正する。

## 保存状況（Round 3 終了時）

`00_PROGRESS.md` の表を参照。

---

<!-- file: code/README.md -->
# Round 3 code

| file | purpose | how to run | output |
|---|---|---|---|
| exp_dsl.py | exhaustive MDL over locate-rule DSLs (DSL_dom, DSL_seq), conditions C1–C7 | `python3 exp_dsl.py` | exp_dsl_output.txt |
| data_audit.py | UD-English-CHILDES counts (Q_STRICT, DECISIVE_STRICT, PRE_ADVCL_NOTAG, ...) with Wilson intervals, dedup by sent_id | `python3 data_audit.py <silver_dir> silver` / `python3 data_audit.py <gold_dir> gold` | data_audit_silver_output.txt, data_audit_gold_output.txt |
| comp_audit.py | condition (b): AUX inside a later clausal dependent (v6 any AUX, v7 finite AUX) | `python3 comp_audit.py <silver_dir>` | comp_audit_output.txt |
| tag_audit.py | tag questions whose subject contains an AUX (parser) | `python3 tag_audit.py <silver_dir>` | tag_audit_output.txt |
| recall_scan.py | regex recall check for decisive questions missed by the parser | `python3 recall_scan.py <silver_dir>` | recall_scan_output.txt, recall_candidates.txt |
| (none) | narrow interactive search | not saved as a script | recall_narrow_output.txt |

Data (not included; CC BY-SA 4.0): UniversalDependencies/UD_English-CHILDES dev 9735fe4; xiulinyang UD-CHILDES silver c313f5f.
All outputs were re-generated in this session and are byte-identical to the committed files (except recall_narrow_output.txt).
Parses are used only for the researcher's counting; the learners in exp_dsl.py see the synthetic grammar's parse trees (see 04).
