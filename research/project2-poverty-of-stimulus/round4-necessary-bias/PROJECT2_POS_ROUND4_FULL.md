# PROJECT2 POS — Round 4: The Information and Inductive Bias Necessary for Human-Like Structural Generalization

統合版。各節は round4-necessary-bias/ の同名ファイルそのもの（証明・仮定・反例・実験条件・失敗・修正履歴を省略していない）。branch project2/poverty-of-stimulus-research、基点 main 04b687c40cabd6afaed7520426af65a8aa0ff37d。自己監査であり独立査読ではない。

---

<!-- file: 00_PROGRESS.md -->
# 00 PROGRESS — Round 4：人間的な構造的汎化に必要な情報と帰納バイアス

## 開始時の状態（2026-12-04 18:32 JST）

| 項目 | 値 |
|---|---|
| 基点 main | `04b687c40cabd6afaed7520426af65a8aa0ff37d`（`git ls-remote` で origin/main と一致を確認） |
| 研究ブランチ HEAD（開始時） | `19a28ff9960cca71ffea20ad0b31fd3b509d14b3`（Round 3 末尾） |
| 履歴の確認 | `git merge-base --is-ancestor` で 7227e92（Round 1）、8a30f8e（Round 2）、19a28ff（Round 3）がすべて HEAD の祖先。このコンテナのローカルブランチをそのまま継承（bundle からの取り込みは不要） |
| push 権限 | **今回は許可された**（`add_repo(push)` を 1 回）。浅い clone `/home/claude/papers` にローカル履歴を fetch し、`project2/poverty-of-stimulus-research` を origin に push。`git ls-remote` で `19a28ff…` を確認。Round 1–3 の履歴がはじめてリモートに載った |
| 保存先 | `research/project2-poverty-of-stimulus/round4-necessary-bias/` |
| 変更しないもの | main、既存論文、他ブランチ、過去ラウンドのファイル。PR・マージ・投稿はしない |

## データ

| 資源 | 状態 |
|---|---|
| UD_English-CHILDES gold（dev `9735fe4`）、UD-CHILDES silver（`c313f5f`） | 前回取得済み、このコンテナに残っている。CC BY-SA 4.0。再配布はしない（コードと集計値のみ） |
| **新たに判明した問題** | silver の 11 ファイルは子ども別ではなく**コーパス別の重複を含む**（例：Adam_Brown・Brown_Eve・Sarah_Brown はいずれも Brown コーパス全体、子の月齢 18.0–62.4 か月）。メタデータに子の識別子はない。Round 3 の「11 児」「Naima の例」は誤り。コーパスは 6 つ（Brown, Kuczaj, Weist, Braunwald, Providence, Thomas）。`speaker_age` は話者本人の年齢で、Target_Child の発話では子の月齢 |

## 仮説（開始時、未証明）

H0：助動詞前置と一致は、**宣言文の主語枠と疑問文の主語枠に同じ充填クラスと同じ素性を割り当てる**という一つの一様性バイアスで扱える。前置では宣言文が非診断的な証拠、一致では疑問文が非診断的な証拠になり、向きが逆になる。

## 最初の実験条件

依頼書 §8 の C0–C7 を、構文木を与えない文字列（O0）の枠モデル族で定義する（`10_EXPERIMENTS.md` に事前固定）。

## 記録（commit ごと、完全 SHA）

| SHA | 内容 |
|---|---|
| a9b1bb70294d1cd45c71b8007048fc009365e594 | 開始。push 許可、コーパスのファイル帰属の問題 |
| 9c802ede02965fd8ce14033f64873985fb46c982 | コーパス定義の事前固定（実行前） |
| a9739653e432ef2f73ad83088b4f90ee0c644e97 | コーパス実行（v1 ＋ 探索的 v2）、手作業判定、精度補正 |
| 718d8719acaaedfc25b45655c611e24d5ca6ff56 | 実験仕様の事前固定とコード（実行前） |
| a2896efcd3b4d2f173dc9ed85d7e96d36a00637a | 実験結果（同点の報告の修正、探索的な閾値 v2）、定理 R の実データ計算 |
| ee219ac49220f7d9146fbed6e56559133c30eae4 | 訂正、障壁と反モデル、B1（定理 U, A）、B2（境界）、B3（定理 R） |
| b8d1fad2aef25886c501be1cc6e13dbaec58c0bd | 文献、観測レベル、情報会計、コーパス監査、実験結果、監査、予測、判定、次の命題 |
| （この commit） | 00 の更新、統合版 PROJECT2_POS_ROUND4_FULL.md |

各段階で origin に push し、`git ls-remote` で一致を確認した。

## 結果の要約

- **定理 U（一様性による一致の移送）**：一致の読み出しを枠間で共有する学習者では、主語が不一致の疑問文・存在文が平叙文の主要部一致を決める（差 ≥ Σ t ln(n/t)）。共有しない学習者は平叙文の直接証拠がない限り決まらない。
- **定理 A**：助動詞を含む複雑主語が他の複雑主語と同じ値なら、H の疑問文が生成される。L の除外は充填部クラスの仮定 X に依存。
- **定理 R（希少性の閾値）**：不在が回避の証拠になるのは、分割の情報利得 Γ = Σ n_i KL(p̂_i‖p̂) が分割の費用を超えるときだけ。英語の子ども向け発話では Γ ≈ 1.2 ナット [0.3, 2.7] < 費用 4.8 ナット。期待件数 λ ≈ 3.6 に対して観測 1。
- **境界（B2）**：枠の一様性 B_U、クラス水準の合併と MDL B_M、読み出しライブラリ B_R、充填部クラスの同定 B_X のどれを外しても、同じ訓練に整合する反モデルがある（PFM 族の中で）。
- **実測**：大人の発話 549,010（6 コーパス）。決定的な極性疑問 1（全数判定）。一致の直接証拠は 1 万発話あたり 1.40、疑問文・存在文の非診断証拠は 2.06。英語の一致は頭 vs 最近接の水準では強い POS の事例ではない。
- **判定**：条件付き GO。採点 60 / 73 / 65（前回 54 / 68 / 60）。
- **次の命題**：X★（主語の境界の分布的同定と、一様性による移送の結合）。

## 最終確認

- 全コード（corpus_r4, sample_extra, corrected_rates, theoremR_corpus, pfm_experiment）を再実行し、保存した出力とバイト単位で一致することを確認した。
- 保存：origin のブランチ `project2/poverty-of-stimulus-research`、`project2-pos-round4.bundle`（前提 main `04b687c40cabd6afaed7520426af65a8aa0ff37d`、main..branch の Round 1–4 全履歴）、`project2-pos-round4.zip`、claude.ai Project `claude/project2-pos/PROJECT2_POS_ROUND4_FULL.md`。

---

<!-- file: 01_BASELINE_CORRECTIONS.md -->
# 01 Round 1–3 の基礎監査と訂正

前回までの結果は独立査読を受けていない。以下の判定は今回の自己監査。

| 結果 | 正しい量化・仮定 | 状態 | 今回の利用 |
|---|---|---|---|
| R1 命題 N・定理 C（二点法） | 平叙文の分布を H/L/C で同一と置いた設定の下界。平叙文からの間接証拠を定義で除いている | [PROVED]（設定内）。一般的な不可能性ではない | 使わない。今回の (U1)・(N-E) は、観測が一致する二世界の非識別という同じ型の既知の議論 [KNOWN] |
| R2 定理 A | 𝔉 に固定した Galois 閉包による NP の同定。Yoshinaka 2015 の枠組みの具体例。非終端記号名の同定ではない。全称的な文脈合成と、一つの共有文脈による代入は別物 | [PROVED]（𝔉 内） | 今回の仮定 X の 𝔉 版。𝔄（PP を含む）への拡張は未証明 |
| R2 P★★ | W → NP \| z の反例を受理済み | [COUNTEREXAMPLE] | 使わない |
| R3 定理 D | F⁺ に固定した DSL。学習者には構文木・平叙文と疑問文の対・前置操作の種類を与えている。`AFTER Adv` も根の子の範疇を読むので文字列学習者ではない。構造の獲得は示していない | [PROVED]（O4 に近い設定） | 主結果に数えない（依頼どおり）。上限・対照として残す |
| R3 定理 D4 | 下の訂正 1 | 訂正 | — |
| R3 W1 | 下の訂正 2 | 訂正 | `08` §4 |
| R3 定理 M・M3 | 下の訂正 3 | 範囲を限定 | `05` §1 |
| R3 コーパス | 下の訂正 4 | 訂正 | `09` |

## 訂正 1：D4 の機能的定義 [PROVED]

Round 3 の (a)「前置副詞節」と (b)「補文述語」は構文型で定義していた。D4 が使ったのは位置の性質だけである。
- (a′) 平叙文で、主節の Aux より**前に**別の Aux がある（主語が単純なら、前置副詞節などの中にある）。
- (b′) 主節の Aux より**後に**別の Aux がある（補文・目的語関係節・副詞節など、何でもよい）。

**訂正後の D4**：FIRST が訓練と整合しない ⇔ (a′) 型の訓練例が 1 件以上ある。LAST が整合しない ⇔ (b′) 型が 1 件以上ある。*Proof.* FIRST は主節より前の Aux を選ぶとき、かつそのときに限り誤る。LAST についても同様。∎
したがって (b) の「補文」に限る必要はなく、目的語関係節などの後置の Aux も LAST を否定する。Round 3 の (b) の計数（v7：節的な従属部の中の定形 Aux）は (b′) の部分集合なので、(b′) の下限になる。D1・D2 の結論は、(a′) の訓練例の先行 Aux が前置副詞節の中にあるとき（単純主語の文ではいつもそう）に成り立つ。

## 訂正 2：W1 の重なり

`08` §4。γ を含む式に訂正。実測の重なりは小さく、数値結論は変わらない。

## 訂正 3：定理 M の使い方

定理 M（安価な上書きの差は O(1)）は次の三つがそろうときにだけ使う。
1. 上書きの条件 r と誤った規則 q が仮説言語で実現でき、その費用が n に依存せず一様に有界であること。
2. 補助的な規則（他の構文の規則）が上書きの有無で変わらないこと（固定できること）。
3. 比較が「同じ訓練に整合するモデルどうし」であること。

系 M3 の O(log d) は、深さの判定をその費用で書ける表現（深さを数える述語がある言語）に限る。どのモデルでも標本量の分離が不可能だという主張には**拡張しない**。今回の PFM では、上書きは「充填部の型」に対して定義され、その型の不一致例が非診断の枠で観測されれば反証される（定理 U3）。

## 訂正 4：コーパスの数え方

1. **子ども別ではない**：silver の 11 ファイルはコーパス単位の重複を含む。たとえば Adam・Eve・Sarah のファイルはいずれも Brown コーパス全体（子の月齢 18.0〜62.4 か月）を含む。子の識別子はメタデータにない。Round 3 の「11 児」は誤りで、正しくは 6 コーパス（Brown, Kuczaj, Weist, Braunwald, Providence, Thomas）。「Naima の例」というファイル名による帰属も誤り。重複を除いたあとの総数（大人の発話 549,010）は正しい。重複した sent_id の本文はすべて一致していた（不一致 0）。
2. **確認数と推定の区別**：決定的な極性疑問「2 件」は確認した件数で、真の総数の推定でも上限でもない。今回の全数判定（自動抽出 7 件）で確認できたのは 1 件。Round 3 の再現率探索で見つけた 1 件（"Do the animals that are patients there get fed every day?"）は今回の抽出には入っていない。
3. **付加疑問 18 件**は大人の発話全体での確認数で、子ども全員がそれを聞いたという意味ではない。
4. **(a) の極性部分の精度**：Round 3 は全疑問の精度 0.75 を極性部分に流用して「約 63」とした。今回、極性部分を判定した結果、精度は 24/40 = 0.60 [0.45, 0.74]、推定は約 50 件 [38, 62]。
5. **wh と極性を分ける**：今回はすべての表で分母を分けた（`09`）。
6. **精度と再現率**：Wilson 区間は精度だけの区間。再現率は抽出外から 60 件を判定して 0 件の取りこぼし（上限は約 5%、件数では情報が少ない）。
7. **クラスタ**：子は識別できないので、(コーパス, 直近の Target_Child の月齢) を録音場面の近似として 1,833 クラスタを作り、比のブートストラップに使った（`09`）。
8. **年齢**：大人の発話の年齢は、直前の Target_Child の発話の月齢で近似した。年齢別の累積表は `09` §4。

---

<!-- file: 02_PRIMARY_LITERATURE.md -->
# 02 一次文献

ラベル：[READ] 本文の該当部分を読んだ／[ABSTRACT ONLY] 要旨・書誌・二次資料のみ／[UNAVAILABLE] 取得不能。今回のセッションで確認した範囲を書く。前回までに確認した書誌（Perfors ら 2011、McCoy ら 2020、Yedetore ら 2023、Kam ら 2008、Berwick ら 2011 など）は Round 3 の `02_LITERATURE.md` を参照。

| 著者・年 | リンク | 範囲 | 観測情報 | 事前構造 | 現象 | 学習目標 | 証明/実験 | 今回との関係 |
|---|---|---|---|---|---|---|---|---|
| Clark & Eyraud 2007, JMLR 8:1725–1745 | jmlr.org/papers/v8/clark07a | [ABSTRACT ONLY] | 正例の文字列 | 代入可能言語という言語クラス | 文脈自由言語（論文中で助動詞前置を議論することで知られる。本文は今回未確認） | 統語的合同の同定 | 多項式の特性集合による極限同定の証明 | 項目水準の存在的代入。今回の (N-M∃)：英語の一致は代入可能でなく、この仮説クラスでは単純主語でも一致が崩れる |
| Pearl & Sprouse 2013, Language Acquisition 20(1), doi:10.1080/10489223.2012.738742 | escholarship.org/uc/item/1tf6r4cf | [ABSTRACT ONLY]（講義資料を含む） | 子ども向け発話に構文注釈をつけたコーパス | 空所の経路（容器の列）を表す構造 | 島制約 | 島の効果の再現 | 確率的な学習器のシミュレーション | `05` §8：今回の閾値学習者が島を学べるかは λ_island 次第。経路の表現を学習者に与えている点が今回の O0 と異なる |
| SCiL 2024 の論文（著者名は今回確認していない） | aclanthology.org/2024.scil-1.5 | [ABSTRACT ONLY] | — | — | 島制約 | Pearl & Sprouse の学習器の限界 | 入力（intake）の仮定を変えたシミュレーション | 島の学習が入力の想定に敏感であること。λ_island の測定の必要性と整合 |
| Ambridge, Rowland & Pine 2008, Cognitive Science 32(1):222–255, doi:10.1080/03640210701703766 | MPI の書誌ページ | [ABSTRACT ONLY] | 誘発産出（子ども） | — | 複雑な極性疑問 | — | 実験 | 要旨によれば、子どもは構造依存性の誤りをときどき産出し、助動詞重複の誤りの型は入力の表層的な共起に敏感だった。今回の定理 A は誤りの型（重複）を予測しない。予測するのは H と C の選択だけ |
| Bock & Cutting 1992 ほか（clause-boundedness） | PMC4528622（Gillespie & Pearlmutter 2013） | [ABSTRACT ONLY]（Gillespie & Pearlmutter の要旨経由） | 成人の誘発産出 | — | 一致の attraction | — | 実験 | 節の境界の仮説：関係節内の名詞は前置詞句内の名詞より誤りを生みにくいとされた。Gillespie & Pearlmutter は時間的な要因をそろえた比較で、この効果が再現しない可能性を報告（要旨）。今回の予測 P4（`12`）は型ごとの非診断データの量に依存するので、この論争に別の説明変数を加える |
| Nozari ほか（Revisiting Agreement） | escholarship.org/uc/item/6dc6q5wq | [ABSTRACT ONLY] | 子どもの産出（参照コミュニケーション課題） | — | 一致の attraction | — | 実験 | 要旨によれば、英語の 5 歳児で頑健な attraction、6 歳以上で attraction asymmetry。子どもの一致は「頭の名詞のみ」ではない。今回の定理 U は能力（competence）の読み出しの選択であり、産出の誤りの率は予測しない |
| Franck ほか 2004, J. Neurolinguistics（フランス語児） | unige.ch のリポジトリ | [ABSTRACT ONLY] | 子どもの産出 | — | 一致 | — | 実験 | 発達とともに attraction の型が変わるという報告（要旨） |
| Vigliocco ほか / Negro & Chanquoy（Springer 1023/A:1008038127807） | link.springer.com | [ABSTRACT ONLY] | 子ども・成人の産出（書字） | — | 一致 | — | 実験 | 要旨によれば、年少児は体系的な数の誤り、5 年生以降で attraction の誤り。attraction は一致処理の自動化の副産物とされる |
| UD-English-CHILDES（Yang ら 2025, arXiv 2504.20304） | arxiv.org/abs/2504.20304 | 前回確認 | — | — | — | — | — | 今回の計数の資料。silver ファイルがコーパス単位で重複することは今回判明（`01`） |
| Crain & Nakayama 1987; Legate & Yang 2002; Pullum & Scholz 2002; Clark & Lappin 2011 | — | [UNAVAILABLE]（本文は今回も未取得） | — | — | — | — | — | 前回と同じ |

## 文献から確認できた事実のうち、今回の主張に効くもの

1. 一致の attraction は成人の産出で頑健に観察され、子どもでもおそらく 5 歳ころから見られる（要旨レベル）。今回の結論「一致は英語の CDS では強い POS の事例ではない」は**能力の水準の主張**で、産出の誤りがないことを意味しない。
2. 子どもの複雑な極性疑問は 6〜7 歳でも正答が約 65% にとどまり、助動詞重複が主な誤りだという報告がある（Ambridge ら、要旨と後続論文の要旨）。定理 A は H と C の選択しか扱わないので、重複の誤りは説明しない。
3. 島制約の学習モデルは、空所の経路を構造として学習者に与えている（Pearl & Sprouse、要旨レベル）。

## 結論を覆しうる先行研究（未確認）

- 一致と助動詞前置を同じ分布的な原理で扱った研究。今回の検索では見つけていないが、網羅的ではない。
- 子ども向け発話で、主語の複雑さが疑問文と平叙文で異なる率（ρ_noaux）を測った研究。今回の定理 R の実測は、これが既知なら新規性が下がる。
- Clark & Eyraud 2007 の本文で、一致による反例がすでに論じられている可能性（代入可能言語の限界として知られている可能性が高い）。その場合、(N-M∃) は [KNOWN]。

---

<!-- file: 03_PHENOMENA_AND_OBSERVATION.md -->
# 03 現象と観測レベル

## 1. 現象

| 現象 | 自然言語上の目標 | 競合仮説 | 診断集合 D | 補助チャネル（非診断） |
|---|---|---|---|---|
| 英語の極性疑問 | 産出・容認性：主語が助動詞を含む極性疑問の形 | H（主節の Aux）、L（最初の Aux）、副詞節を飛ばす FIRST（Round 3 の混合規則）、C（回避）、浅い深さの境界、語彙に依存する例外 | 主語の内部と主節の Aux が異なる文 | 平叙文の複雑主語（助動詞を含むもの、含まないもの）、目的語位置の複雑名詞句、助動詞を含まない複雑主語の疑問文、付加疑問 |
| 主語・動詞の一致 | 産出・容認性：主語の主要部と後続の名詞の数が異なる平叙文の動詞の形 | 主要部、最近接の名詞（attraction）、最初の名詞、局所窓、確率的な混合 | 主要部と後続の名詞の数が異なり、動詞が数を区別する平叙文 | **疑問文・存在文の不一致主語**（動詞が主語より前にあるので最近接 = 主要部）、主要部の前の名詞（複合語・所有格）、単純主語 |
| 島制約（候補） | 容認性の段階 | 距離の制限、意味・語彙の制約、構造の制約、処理の制約 | 関係節・付加詞の内部からの抽出 | 空所と先行詞の分布 | 

**理解・容認性・産出・一般化の区別**：今回の定理はすべて「学習者が生成する言語（どの文字列を生成するか、どの形を予測するか）」についてのもの。理解（文の解釈）と産出の誤り率は扱っていない。

**一致は POS の事例として妥当か**：大人の平叙文で主要部と後続名詞の数が異なり、動詞が数を区別する例は、精度補正後で約 77 件（大人の発話 1 万件あたり 1.40）。前置の決定的な例（約 0.018）の約 80 倍である。ただし次の二つが学習者には反例に見える。(i) 量化的な主語（a lot of N, the rest of N）では動詞が補部の名詞と一致するのが普通（今回の判定で DECL_MMPOST の不採用 19 件のうち 9 件）。(ii) 等位主語。判定：**英語の一致は、頭 vs 最近接の水準では強い POS の事例ではない**。POS の事例として残るのは、(i)(ii) を含めた「どの名詞句が主要部か」の同定である。

## 2. 観測レベル

| レベル | 内容 | 今回の使用 |
|---|---|---|
| O0 | 生の発話文字列（正例）。話者・順序・発話境界は使ってよい | **主結果**（定理 U, A, R, S）はこのレベル。ただし仮定 X を除く |
| O1 | O0 ＋ 独立に支持できる音声・形態の手掛かり | 対照 C3 で名詞の数を与えた（数ビット：名詞ごとに 1 ビット）。結果は O0 と同じ |
| O2 | 意味・指示対象の部分的な対応 | 使っていない。主要部の同定（`07` §4）には O2 が要る可能性がある [CONJECTURE] |
| O3 | 平叙文と疑問文の対など | 使っていない（Round 3 では使っていた） |
| O4 | 正解の構文木・主節位置 | 使っていない（Round 3 の定理 D は O4 に近い） |

研究者が UD 解析でコーパスを数えることと、学習者に与えることは厳密に分けた。学習者が知っている（与えられている）ものは、端の枠の集合 Φ（文頭・文末の固定長の文脈）、特徴ライブラリ F、充填部クラス X（仮定 X）。名詞であること（"the" の直後に来る語）と名詞の数は O0 から学習者が求める。

**予測の形式**：変換対を与えないので、学習者は「疑問文を平叙文から作る」のではなく、**枠ごとの充填部の分布**を学ぶ。前置の問題は「助動詞を含む複雑主語が Q 枠に来るか（H/C）」「来るとすればどの文字列か（H/L）」として、一致の問題は「D_A の充填部の後にどの Agr が来るか」として定式化した。対応を推定する費用は生じない。そのかわり L の除外は充填部クラス X に依存する。

---

<!-- file: 04_MODELS_AND_INFORMATION_BUDGET.md -->
# 04 モデルと情報会計

## 1. 候補 A–C の比較と選択

| 候補 | 内容 | 今回の判断 |
|---|---|---|
| A 分布的インターフェース＋合成的文法 | 文脈の交差表から範疇・素性を推定し、再帰規則を推定する | **部分的に採用**：端の枠と充填部（Lemma 2）、充填部への値（読み出し）、枠ごとの分布。再帰規則の推定は仮定 X に押し込めた |
| B 多視点の潜在構造 | 視点の条件付き独立性、テンソル分解 | 不採用。有限の範疇の識別は再帰的な汎化を含意しないうえ、条件付き独立性を自然言語で正当化できない。今回の課題（一致の読み出し、枠の選択）は多項分布の比較で足りた |
| C 再利用・モジュール性のあるプログラム学習 | 共有の有無を仮説として選び、全費用を数える | **選択規則として採用**：B_U を課す場合と課さない場合（分割）を同じ符号で比べた（実験 C4/C5）。共有ポインタの費用は、分割モデルで群ごとに特徴を数えることで計上した |

選んだルート：**A の端の分解 ＋ C の MDL ＋ 多項分布の PFM**。失敗の記録：一つの χ を二つの課題で共有する設計は、不在による回避と読み出しの選択が混ざって解釈できなかった（`06` §5）。

## 2. 情報会計（依頼書 §5.3 の表）

| 項目 | 内容 |
|---|---|
| 世界 | 𝔄（`10` §0.1）：前置詞句・目的語関係節・主語関係節、数の一致、DECL/Q/OBJ/EXIST の 4 枠。競合：w_L, w_C, w_N^D, w_N^U、型ごとの上書き |
| 訓練観測 | 正例の文字列のみ（O0）。対・意味・負例・所属質問・構文木なし |
| 事前知識 | 端の枠の集合 Φ、特徴ライブラリ F（fn, ln, cx, ax, th）、符号（BIC と ln\|F\|）、仮定 X（充填部クラス） |
| 学習目標 | D_A の一致形、D_Q の枠の許容（H/C）と形（H/L） |
| 失敗の型 | 最近接一致（attraction）、L、C（回避）、未決定 |
| 費用 | 負の対数尤度 ＋ ½ ln n × パラメタ数 ＋ ln\|F\| × 特徴数 |

## 3. 符号の頑健性

- BIC の係数 ½ を c に変えると、定理 R の閾値は Δκ = c · ln N + ln 5 になる（N ≈ 600）。実データの Γ の点推定 1.18 ナットに対しては、c = 0 でも ln 5 ≈ 1.61 > 1.18 なので H。ただし Γ の区間の上端 2.68 に対しては c ≥ 0.17 が要る。決定的な例が 0 件だった場合（Γ ≈ 3.3）は、点推定で c ≥ 0.27 が要る。
- 定理 U2 の差（t ln(n_c/t) 以上、数百ナットの規模）は符号の定数に比べて大きく、符号の変更で反転しない。
- 定理 U1・U4 の同点は尤度の完全な一致による。符号の選び方に依存しない。

---

<!-- file: 05_OBSTRUCTIONS_AND_COUNTERMODELS.md -->
# 05 障壁と反モデル

## 1. 安価な上書き（依頼書 §5.1）

- **前置**：PFM で C 型の上書きは「ax で値を分割し、Q 枠の確率を 0 にする」ことにあたる。この上書きが不利になるかどうかは**定理 R** で決まる。分割の情報利得 Γ が費用 Δκ より小さければ合併（H）が選ばれる。英語の子ども向け発話では Γ ≈ 1.2 ナット < Δκ ≈ 4.8 ナット（`08` §2）。上書きを不利にしているのは**追加の経験ではなく、一般的な簡潔さ（BIC）と、不在が情報を持たないこと**である。
- **一致**：型 T の充填部で最近接の読み出しに切り替える上書きは、T 型の不一致の充填部が疑問文・存在文で観測されれば反証される（定理 U3）。観測されなければ、差は定数（構造の費用と ½ ln n）にとどまる。実データでは前置詞句型・関係節型の両方が wh 疑問で観測されている（`09` の判定例：「the cowboy that wears boots」「the boxes that the Tesco man brought」「the plate of biscuits」など）。
- 定理 M（Round 3）は、この二つの形で PFM に持ち込める。どちらでも「有限の正例から任意の計算可能な規則の正しさ」は保証しない。

## 2. 独立タスク世界（§5.2）

補助現象の生成器をまったく同じにして、目的現象だけを変えた世界の組。

| 組 | 補助の観測 | 目的の診断 | 観測分布 |
|---|---|---|---|
| w* と w_N^D（平叙文だけ最近接と一致） | 同じ | D_A で異なる | D_A を除けば同一 |
| w* と w_L | 同じ | D_Q で異なる | D_Q を除けば同一 |
| w* と w_C | 同じ | D_Q で異なる | D_Q を除けば同一（D_Q の確率質量だけ違う） |

これらの組は訓練分布が同一なので、**どんな学習者も観測だけからは両方で正しくなれない**（二点法、[KNOWN]）。共有の**証拠**と共有の**仮定**を分けると、こうなる。
- 一様性（B_U）は仮定であり、証拠ではない。B_U のもとで、Q/存在文の不一致データが平叙文の予測を決める。尤度が変わる場所は Q と EXIST の不純なセル（定理 U2）である。
- w_N^U（すべての枠で最近接と一致）は Q/存在文の不一致データで観測上 w* と区別できる。これは証拠による区別であり、仮定はいらない。

## 3. 構造の付け替え（§5.3）

- **ラベル置換だけの非識別**：数の値 s/p の入れ替え、特徴の名前の入れ替え。診断予測は変わらない。
- **実質的な非識別**：U1 の状況（Q/存在文に不一致がない）では、χ¹ = {fn} と {ln} が同じ表面分布を与え、D_A の予測が逆になる。これは「主要部が最初」と「主要部が最後」の二つの潜在構造の付け替えにあたる。英語の複合名詞（主要部が最後）を加えると、fn 自体も否定される（`07` §4）。
- **𝔉 の P★★ 反例**（Round 2）：分布的範疇と著者の非終端記号は同一視できない。今回の仮定 X は分布的範疇（L(NP) という文字列集合）だけを要求し、ラベルは要求しない。

## 4. 線形・局所の近道（§5.4）

- 読み出しライブラリの fn と ln はどちらも**文字列上の線形な関数**である。今回の結果は「構造的な規則の勝利」ではない。**正しい充填部（端の分解）と枠をまたいだ一様性**のもとで、線形の読み出しのうち正しいものが選ばれる、という結果である。構造が働いているのは (i) 端の分解（Lemma 2）、(ii) 充填部クラス X（仮定 X）、(iii) 𝔄 で主要部が最初に来ること（Lemma 1）の三か所。
- 括弧や品詞を学習者に与えていない。名詞の数は単純主語から学習者自身が求める（O0）。名詞であることは「the の直後」という分布で決まる（`10` の実装：λ は単純主語 "the w" の w に与える）。
- 正則関数・2DFA による位置選択の一般的な排除は**していない**。端の分解が O0 で計算できるのは 𝔄 の述語が 1 語だからで、一般の英語では主語の右端を見つける問題が残る（`14`）。

## 5. 経験の水増し（§5.5）

| 情報 | 今回の主結果で使ったか |
|---|---|
| 正例の文字列 | 使った（O0） |
| 平叙文と疑問文の対 | 使っていない |
| 意味の対応 | 使っていない |
| 負例・所属質問 | 使っていない |
| 正解の構文木・品詞 | 使っていない（コーパスの UD 解析は研究者側の計数だけ） |
| 名詞の数 | 単純主語の分布から学習（C3 だけ O1 として与えた対照） |
| 充填部クラス X | **仮定した**（仮定 X）。L の除外だけに使う |

## 6. 仮定の反転（§5.6）

`07` §2 の表。B_U・B_M・B_R・B_X・証拠条件のそれぞれを外すと、反モデルが同じ訓練に整合し、診断で誤るか未決定になる。必要性はこの PFM 族の中のものに限る。

## 7. 第二の現象への転用（§5.7）

符号（BIC の係数 ½、構造の費用 ln|F|）と特徴ライブラリは前置と一致で同じものを事前に固定した（`10` §0）。一致の診断データを見る前に符号を固定した。唯一の事後変更は、一つの χ を二つの課題で共有する設計を、課題ごとの読み出し（χ¹, χ²）に分けたこと（`06` §5、事後の理論修正として記録）。

## 8. 島制約（第三の候補）：適用の限界 [CONDITIONAL / CONJECTURE]

島制約は位置選択ではない。ここでは定理 R の帰結だけを述べる。
- 島の違反（関係節の内部からの wh 抽出）は正例に現れない。統合モデル（「名詞句の内部からの抽出」をまとめたクラス）のもとでの期待件数を λ_island とすると、定理 R の学習者は **λ_island > Δκ のときだけ島を学ぶ**。
- 同じ学習者は、前置では λ ≈ 3.6 < Δκ なので**汎化する**。したがって、一つの閾値学習者が前置と島の両方を正しく扱えるのは、λ_island が λ_aux よりかなり大きいとき（統合クラスでの抽出が十分に頻繁なとき）に限る。
- 名詞句内部からの抽出そのものが子ども向け発話で稀なら（Pearl & Sprouse 2013 は対象の依存関係が稀だと述べている。本文は要旨・講義資料のみ確認 [ABSTRACT ONLY]）、λ_island は小さく、**この学習者は島を学べない**。その場合、島には PFM にない別のバイアス（たとえば容器の経路ごとの確率を平滑化して扱う Pearl & Sprouse 型の学習者）が要る。
- λ_island は今回測っていない（空所の注釈が要る）。島制約を前置・一致と同じ原理で説明したとは主張しない。

---

<!-- file: 06_B1_RECOVERY_AND_TRANSFER.md -->
# 06 B1：構文木を与えない学習での潜在インターフェースと現象間の移送

## 0. 要約

構文木・品詞・主語位置・変換対を与えず、**文字列（O0）**だけを観測する確率的な枠クラス学習者（PFM）を定義した。この学習者は、文の端に固定された文脈（枠）の間の文字列（充填部）に、読み出し関数 χ で値を与える。そのうえで、枠の種類ごとに「どの一致形が来るか」と「どの枠に現れるか」を多項分布で表す。

主結果は次の三つ。
1. **定理 U（一様性による移送）**：一致の読み出し χ¹ を枠のあいだで共有する（一様性）と、**疑問文・存在文**の非診断データが平叙文の一致を決める。共有しない（分割）学習者では、平叙文の一致は平叙文の不一致例がない限り決まらない。
2. **定理 A（前置）**：枠分布の読み出し χ² で、助動詞を含む複雑主語が他の複雑主語と同じ値を取るなら、主語が助動詞を含む疑問文は H の形で生成される。この合併が選ばれるかどうかは**定理 R**（`08`）で決まる。
3. 二つの現象では非診断の向きが逆になる。前置では平叙文と目的語位置が非診断で、疑問文が診断である。一致では疑問文と存在文が非診断で、平叙文が診断である。同じ一様性バイアスが両方を扱う。

条件付きの部分：L 型の疑問文を除外するには、**充填部のクラス X**（名詞句の文字列集合）が同定されていることが要る（仮定 X）。これは Round 2 の定理 A が 𝔉 の NP について示した種類の結果で、𝔄（前置詞句を含む）については未証明。

## 1. 定義（English）

**World 𝔄** (`10` §0.1). Σ is the disjoint union of {the}, N_s, N_p, P, {that}, {is}, {are}, {can}, Pred, {saw}, {I, there, ., ?}.
NP_n → the N_n | NP_n PP | NP_n RC_n;  PP → P NP_m;  RC_n → that Agr_n Pred | that NP_m saw;  Agr_s = {is, can}, Agr_p = {are, can}.
Sentences: DECL = NP_n Agr_n Pred . ; Q = Agr_n NP_n Pred ? ; OBJ = I saw NP_m . ; EXIST = there Agr_n NP_n . (Agr ∈ {is, are} in EXIST).
For u ∈ L(NP): fn(u) = number of the first noun of u; ln(u) = number of the last noun of u.

**Lemma 1 (head = first noun) [PROVED].** For every u ∈ L(NP_n), fn(u) = n.
*Proof.* Induction on derivations: the N_n has first noun N_n; NP_n PP and NP_n RC_n begin with a string of L(NP_n). ∎

**Lemma 2 (edge segmentation is O0-computable and unique) [PROVED].** Let Φ = {DECL_{a,p} = (ε, a p .), Q_{a,p} = (a, p ?), OBJ = (I saw, .), EXIST_a = (there a, .)}. Every sentence s of 𝔄 has exactly one decomposition s = l u r with (l, r) ∈ Φ, and u is the subject (object) NP.
*Proof.* The group is determined by the first token and final punctuation (I → OBJ; there → EXIST; an Agr token with final ? → Q; the with final . → DECL); within a group, l and r have fixed lengths (0/1/2 and 3/2/1), so u is determined. ∎
*Remark.* This uses only the observable edges. It does not give constituent structure inside u, nor the subject boundary in sentences whose predicate has unbounded length (the general case is open; `14`).

**Observation.** Each training sentence yields a triple (g, a, u): group g ∈ G = {DECL, Q, OBJ, EXIST}, agreement form a (None for OBJ), filler u.

**Readout library.** F is a finite set of functions Σ* → finite sets; in this run F = {fn, ln, cx, ax, th} with cx(u) = [|u| > 2], ax(u) = [u contains is/are/can], th(u) = [u contains that]. For χ ⊆ F, χ(u) is the tuple of values. Noun number is not given: λ(w) for a noun w is learned from simple fillers "the w" by which of is/are co-occurs with it (O0; Lemma 2 makes this a count over observed triples).

**PFM.** A model is M = (χ¹_g (g ∈ {DECL, Q, EXIST}), χ², θ¹, θ²) with
P(g, a | u) = θ²_{χ²(u)}(g) · θ¹_{g, χ¹_g(u)}(a).
- *Frame-uniform* (bias B_U): χ¹_DECL = χ¹_Q = χ¹_EXIST (one agreement readout for all frames).
- *Split*: the χ¹_g are chosen independently.
(The filler marginal π(u) is common to all models and cancels; generation outside the learned filler class X is excluded by π, see Assumption X.)

**Code length (BIC-MDL).** L(M; S) = −ln P̂(S) + Σ_cells (d_cell/2) ln n + c(M), where P̂ uses maximum-likelihood parameters, a cell is a (value) for θ² or a (group, value) for θ¹ with ≥ 1 observation, d_cell = (number of outcomes − 1), and c(M) = ln|F| × (number of selected features, counted once per distinct readout). For the agreement task only observations with a number-distinctive form (is/are) are used (the modal can carries no number; Assumption D).

**Predictions.** For a diagnostic triple (g*, u): agreement = argmax_a θ¹_{g*, χ¹(u)}(a) if the cell has data, otherwise *undetermined*; frame admissibility = [θ²_{χ²(u)}(g*) > 0] if the value has data, otherwise undetermined.

**Assumption X (filler class) [CONDITIONAL].** The learner's filler marginal π has support exactly L(NP) (e.g. obtained by a distributional class-identification result of the Round 2 Theorem A type for 𝔄).

## 2. 定理 U：一様性による一致の移送 [PROVED IN THIS RUN]

Let S be a finite sample of observations from L(𝔄) \ D_A, where D_A = DECL sentences whose subject u has fn(u) ≠ ln(u) and form a ∈ {is, are}. Let S¹ be its distinctive-form observations in DECL, Q, EXIST. Consider agreement readouts χ¹ ∈ {{fn}, {ln}} (and refinements below).

**(U1) Non-identifiability without cross-frame evidence.** If every (g, a, u) ∈ S¹ has fn(u) = ln(u), then for every group g the cells of {fn} and {ln} contain identical observations, so the uniform models with χ¹ = {fn} and χ¹ = {ln} have equal code length, and they predict opposite forms on every u ∈ D_A.
*Proof.* On S¹ the two readouts coincide observation by observation, so the partitions into cells, the ML parameters, the likelihoods and the parameter counts coincide; the structural costs are equal (one feature each). On u ∈ D_A, the cell (DECL, fn(u)) contains simple subjects with form Agr_{fn(u)} only, and the cell (DECL, ln(u)) contains only Agr_{ln(u)}, by the grammar. ∎

**(U2) Transfer under frame-uniformity.** Suppose S¹ contains t ≥ 1 observations (g, a, u) with g ∈ {Q, EXIST} and fn(u) ≠ ln(u), and, for each such g and each number value v occurring as ln(u) among them, at least one observation (g, Agr_v, u′) with fn(u′) = ln(u′) = v. Then
 L({ln}; S) − L({fn}; S) ≥ Σ_c t_c ln(n_c / t_c) > 0,
where c ranges over the cells (g, v) of {ln} that receive mismatched observations, t_c is their number and n_c the cell size. Consequently, the frame-uniform MDL learner restricted to these two readouts selects {fn}, and predicts the head form on every u ∈ D_A.
*Proof.* By the grammar every distinctive form agrees with fn (Lemma 1 and the rules), so every cell of {fn} is pure and its empirical entropy is 0. In the cell c = (g, v) of {ln}, the t_c mismatched observations carry Agr_{¬v} and the others carry Agr_v; its negative log-likelihood at the ML estimate is n_c · h(t_c/n_c) ≥ t_c ln(n_c/t_c) (binary entropy bound h(x) ≥ x ln(1/x)), and it is > 0 because both outcomes occur. The cell sets of the two readouts have the same values {s, p} per group, so the parameter and structural costs are equal. Since χ¹ is shared, the DECL prediction uses fn: the cell (DECL, fn(u)) contains simple subjects with form Agr_{fn(u)}. ∎

**(U3) Readout refinements and overrides (cheap override for agreement).** Let χ¹ = {fn} ∪ E for features E (e.g. {ln}, or an override "use ln when th(u)"). On S¹ every refinement of {fn} still has pure cells, so its likelihood equals that of {fn} and its code length is larger by its extra parameters and structural cost. An override that uses ln on a filler type T is refuted (its cells become impure, as in U2) iff S¹ contains a mismatched Q/EXIST observation of type T; otherwise it costs only its extra structural and parameter terms, a constant independent of |S| except for the ½ ln n per extra cell.
*Proof.* As in U2, cell by cell. ∎
This is the Round 3 Theorem M at the level of filler types. The override is not refuted by "diagnostic absence"; it is refuted by **attested mismatched fillers of the same type in a non-diagnostic frame**.

**(U4) Necessity of uniformity for the transfer.** For split models, χ¹_DECL is chosen from DECL observations alone. If S¹ has no DECL observation with fn ≠ ln, then χ¹_DECL = {fn} and χ¹_DECL = {ln} tie exactly (U1 applied to DECL), whatever S contains in Q and EXIST. Hence no split learner's DECL prediction on D_A is determined by the Q/EXIST evidence.
*Proof.* The split code length is a sum of independent terms, one per group; the DECL term depends only on DECL observations. ∎

## 3. 定理 A：前置（枠の選択）[PROVED IN THIS RUN；L の除外は CONDITIONAL]

Let D_Q = Q sentences whose subject u satisfies ax(u) (a subject relative containing Agr). Consider frame readouts χ² ∈ {{cx}, {cx, ax}} (with any further features held fixed).

**(A1)** If χ² = {cx}, S contains at least one Q observation with a complex filler (cx = 1, ax = 0), and at least one observation of an ax-filler in some frame, then θ²_{cx=1}(Q) > 0, so every u ∈ L(NP) with ax(u) is admissible in the Q frame; the generated string is a u p ? with a = Agr_{fn(u)} — the H question. Under Assumption X, the L question (first Agr fronted) is not generated, because its filler is not in L(NP).
*Proof.* Admissibility is by definition; the agreement form follows from U2 (or from simple subjects if U2's hypothesis fails, in which case the form is undetermined but the frame choice is still H). For the L question a₁ x p ?, the filler between a₁ and p is u with its first Agr deleted and the main Agr inserted after the relative clause; deleting the Agr of a subject relative "that Agr p" leaves the factor "that p" (p ∈ Pred), which no string of L(NP) contains (after "that", every NP continues with an Agr or with "the"). ∎

**(A2)** If χ² = {cx, ax} and S has no Q observation of an ax-filler, then θ²_{(1,1)}(Q) = 0: the model predicts avoidance (C) on D_Q.

**(A3) Selection.** Which of (A1) and (A2) the MDL learner chooses is given exactly by Theorem R (`08` §1): the split is chosen iff the empirical information n₁ KL(p̂₁‖p̂) + n₂ KL(p̂₂‖p̂) exceeds its extra cost.

## 4. 二つの現象の対応

| | 前置（frame choice, χ²） | 一致（agreement, χ¹） |
|---|---|---|
| 共有されるもの | 充填部の値と枠分布（複雑主語が Q 枠にも来る） | 一致の読み出し（すべての枠で同じ χ¹） |
| 非診断の証拠 | 複雑主語の平叙文・目的語（ax を含む充填部が X に属すること）、助動詞を含まない複雑主語の疑問文（複雑主語の値が Q 枠をとること） | 主語が不一致の**疑問文・存在文**（主語より前に Agr があるので「最も近い名詞」と「頭の名詞」が一致する） |
| 診断 | 主語に Agr を含む疑問文（D_Q） | 主語が不一致の平叙文（D_A） |
| 競合 | L（充填部クラスの外：仮定 X）、C（ax による分割：定理 R） | 最近接（ln：U2 で反証）、分割学習者の未決定（U4）、型ごとの上書き（U3） |
| 実データ（`09`） | 決定的な疑問 1、複雑主語の疑問（Agr なし）約 28、平叙文の Agr を含む複雑主語 約 66 | 平叙文の不一致 約 77（直接証拠）、疑問文・存在文の不一致 約 113（非診断） |

**注意（定義上の帰結ではない理由）**：一致と前置に共通なのは「同じ HEAD」ではなく、**枠をまたいで充填部に同じ値を与える**という制約である。この制約は前置では χ² に、一致では χ¹ に効き、二つの読み出しは別々に選ばれる（定理 U と A は独立に証明され、実験 C4/C5 で別々に効く）。共通部品を仮定した帰結ではなく、**同じ種類の制約が二つの独立な選択問題に効く**ことが主張である。

## 5. 失敗したルート [FAILED ROUTE]

- 一つの χ を一致と枠選択で共有する版（`10` の事前固定どおりの実験）：χ に (fn, ln) を含めると、不一致の充填部が平叙文に現れないこと自体が枠分布の情報になり、一致のセルが空になって予測が未決定になった（C1/C2 の seed 1, 2）。これは**診断の不在が間接否定証拠として働く**現象で、定理 R の一致版である。一致と枠選択の読み出しを分ける（定理 U と A）と、二つの効果は分離できる。この分離は実験を見たあとの理論の修正なので、`10` では事後の変更として記録した。

---

<!-- file: 07_B2_NECESSITY_SUFFICIENCY.md -->
# 07 B2：証拠と帰納バイアスの境界

## 0. 枠組み

世界 W、観測 O、診断予測 f、バイアス B（仮説制約または選択規則）。ここでは
- W = 𝔄 とその競合（`05` の反モデル族）、
- O = O0（文字列の正例。Lemma 2 の端の分解だけを使う）、
- f = D_A での一致形と D_Q での枠の許容（H / C）、
- B = 次の四つの構成要素の組。

| 記号 | バイアスの構成要素 | 種類 |
|---|---|---|
| B_U | 枠の一様性：一致の読み出し χ¹ をすべての枠で共有する | 仮説制約（共有制約） |
| B_M | クラス水準の合併と MDL：充填部を値（クラス）にまとめ、値の分割は符号長の利得がその費用を超えるときだけ行う | 選択規則（一般的な簡潔さ） |
| B_R | 読み出しライブラリ F が「最初の名詞の数」fn を含む（ln, ax などの競合も含む） | 仮説空間の内容 |
| B_X | 充填部クラス X = L(NP) の同定（仮定 X） | 仮定（未証明の部分問題） |

**順序の区別**：仮説集合の包含（B_U は分割モデルの部分集合）、与える情報の包含（O0 ⊂ O1 ⊂ …）、符号の費用（B_M の係数）は別の順序で、混同しない。

## 1. 十分性 [PROVED IN THIS RUN（B_X は CONDITIONAL）]

**定理 S（同じモデルでの十分条件）。** B_U ∧ B_M ∧ B_R ∧ B_X の学習者は、訓練 S ⊆ L(𝔄) \ (D_A ∪ D_Q) が次を満たすとき、D_A のすべてで頭の名詞と一致する形を予測し、D_Q のすべてで H の疑問文を生成する（L も C も生成しない）。
- (E-agr) 疑問文または存在文で主語が不一致の観測が 1 件以上あり、定理 U2 の付随条件を満たす。
- (E-fr1) 助動詞を含む複雑主語が、疑問文以外の枠（平叙文・目的語）に観測される。
- (E-fr2) 助動詞を含まない複雑主語の疑問文が 1 件以上ある。
- (E-thr) 定理 R の不等式：分割の情報利得 < 分割の費用。

*Proof.* U2 で χ¹ = {fn} が選ばれ（B_U, B_M, B_R）、D_A の予測は頭の名詞と一致する。定理 R の不等式から χ² は ax で分割されず、A1 により D_Q の充填部は Q 枠を許容する。L は B_X で除外される（A1）。∎

依存関係：未知語（cup/cups：単純主語でしか現れない）は、λ を単純主語から求めるので fn が定義される。未経験の深さ（深さ 2 の PP）は fn・ln・cx・ax が任意長の充填部で定義されているので予測が出る。これらの汎化は読み出しライブラリが文字列上の関数であることによる。構造の帰納法ではない（Lemma 1 が fn = 頭であることを保証する）。

## 2. 必要性：一つ外すと反モデルが作れる [PROVED IN THIS RUN]

各項目で、外した学習者が S（定理 S の条件を満たす同じ訓練）に対し、診断で誤るか未決定になることを示す。

**(N-U) 一様性なし。** 分割学習者は D_A で未決定（定理 U4）。前置についても、Q 枠の値を Q の観測だけから決める分割版 χ²_Q を許すと、ax の充填部は Q で一度も観測されないので、Q 用の分類で ax を分ける版と分けない版が同じ尤度になり、未決定になる（U4 と同じ論法）。
**反モデル**：w_N^D（平叙文だけ最近接の名詞と一致、疑問文・存在文は頭の名詞）は S を生成でき、分割学習者の同点の勝者の一つ。

**(N-M) クラス水準の合併なし。**
- *(N-M∀) 項目水準の全称的閉包（Galois / SCL 型、正例のみ）*：充填部 u の予測枠 = C(u)''。C(u) = {DECL, OBJ} の ax 充填部 u について、u 自身が C(u) をもち Q をもたないので C(u)'' ∌ Q。よって D_Q で C（過少一般化）。一致も同様に、未観測の不一致主語は平叙文に生成されない。[PROVED]
- *(N-M∃) 項目水準の存在的代入（Clark–Eyraud の代入可能性）*：「the key」と「the keys」は OBJ 枠を共有するので合同になり、代入可能な閉包は「the keys is here .」を含む。L(𝔄) は代入可能言語ではなく、SGL 型の学習者の仮説は**単純主語でも**一致の誤りを生成する。[PROVED]
- *(N-M0) 選択規則なし（最尤のみ、費用なし）*：最も細かい読み出し F 全体が常に最尤なので、ax による分割（C）と (fn, ln) の分割（D_A のセルが空になり未決定）が選ばれる。[PROVED：細分は尤度を下げない]

**(N-R) 読み出しライブラリに fn がない。** F = {ln, cx, ax, th} では、D_A の予測はつねに最近接と一致する（U2 の不純なセルを避ける読み出しがないので、ln のもとで最尤）。これは「線形の最近接」しか持たない学習者の誤り（attraction）である。[PROVED, trivial]

**(N-X) 充填部クラスの同定なし。** π の台が L(NP) より大きく、たとえば「the N that Pred Agr」を含むなら、L の疑問文は A1 と同じ論法で許容される。仮定 X を外した反例：π の台を Σ* にすれば、Q 枠のすべての文字列が許容される。[PROVED, trivial] **この部分が未解決の中心**（`14`）。

**(N-E) 証拠の必要性。**
- E-agr がなければ（Q/存在文の不一致 0）、U1 により一様学習者も未決定。
- E-fr2 がなければ（助動詞なしの複雑主語の疑問文 0）、複雑主語の値は Q 枠の観測を持たず、D_Q は C（A2 と同じ）。
- E-thr が破れれば（利得 > 費用）、C が選ばれる。

## 3. 境界の形

| 外したもの | 前置の結果 | 一致の結果 |
|---|---|---|
| なし（定理 S） | H | 頭の名詞 |
| B_U | 未決定 | 未決定 |
| B_M（∀ 閉包） | C | 未観測の型は生成しない |
| B_M（∃ 代入） | — | 単純主語でも一致が崩れる |
| B_M（選択なし） | C | 未決定 |
| B_R（fn なし） | H | 最近接（attraction） |
| B_X | L も許容 | — |
| 証拠 E-agr | — | 未決定 |
| 証拠 E-fr2 | C | — |

**最弱の B は示していない。** 上の各構成要素は互いに包含関係にない（B_U は共有の制約、B_M は選択規則、B_R は仮説空間の内容、B_X は部分問題の解）。比較不能な極小条件の組であり、Pareto 型の境界として述べるのが正確。また、この必要性は「この PFM 族の中で一つ外すと反モデルがある」という意味であり、**仮説空間の外の学習者に対する必要性は主張しない**。

## 4. 言語固有か一般的か

- B_U（枠をまたいだ一様性）と B_M（MDL）は言語に固有でない一般的な原理として定式化した。
- B_R の内容（fn という読み出しが候補にあること）は、主要部が最初に来る英語の名詞句では線形の関数で書ける。**主要部の位置が言語・構文で変わる場合（複合名詞 "the cabinet keys" では主要部が最後）、fn は主要部ではない**。コーパスでは主要部の前の不一致（MMPRE）が平叙文で 222 件抽出され、214 件が主要部と一致していた。この実測は fn も否定する（`09`）。したがって B_R を「主要部」に一般化するには、名詞句内部の構造（主要部の同定）が要る。ここが構造依存性の残りの核で、文字列関数のライブラリでは扱えない。[CONJECTURE：主要部の同定は B1 の候補 A（分布的インターフェース）で回復できる]
- B_X は分布的範疇の同定問題で、Round 2 の定理 A が 𝔉 で解いた種類のもの。

---

<!-- file: 08_B3_QUANTITATIVE_BOUNDS.md -->
# 08 B3：刺激の量と構造的汎化

## 1. 定理 R（希少性の閾値）[PROVED IN THIS RUN]

**Setting.** A multinomial frame model with one class value v whose observations have empirical frame distribution p̂ over G. A candidate split of v into v₁ (the diagnostic subclass, e.g. ax = 1) and v₂, with n₁, n₂ observations and empirical distributions p̂₁, p̂₂ (so p̂ = (n₁p̂₁ + n₂p̂₂)/(n₁ + n₂)).

**Theorem R.** The maximum-likelihood negative log-likelihoods satisfy exactly
 NLL_merged − NLL_split = n₁ KL(p̂₁ ‖ p̂) + n₂ KL(p̂₂ ‖ p̂) =: Γ.
Under BIC-MDL with extra cost Δκ for the split (here (|G|−1)/2 · ln n plus the structural cost of the feature), the split is selected iff Γ > Δκ.
If the diagnostic subclass has zero observations in frame g* (k = 0) and p̂₁ = p̂₂(· | G \ {g*}), then
 Γ = n₁ ln(1/(1 − p̂(g*))) + n₂ KL(p̂₂‖p̂),   p̂(g*) = n₂ p̂₂(g*)/(n₁ + n₂),
and n₁ ln(1/(1 − p̂(g*))) ≥ n₁ p̂(g*) =: λ, the expected number of g*-observations of the subclass under the merged model (≈ n₁ p̂₂(g*) when n₂ ≫ n₁).
*Proof.* NLL_merged = Σ_i Σ_g n_i p̂_i(g) ln(1/p̂(g)), NLL_split = Σ_i Σ_g n_i p̂_i(g) ln(1/p̂_i(g)); subtracting gives Σ_i n_i Σ_g p̂_i(g) ln(p̂_i(g)/p̂(g)). For k = 0, since p̂₁ is supported on G \ {g*}, KL(p̂₁ ‖ p̂) = ln(1/(1 − p̂(g*))) + KL(p̂₁ ‖ p̂(·|G\{g*})); the merged conditional p̂(·|G\{g*}) is a mixture of p̂₁ and p̂₂(·|G\{g*}), which are equal by assumption, so the second term is 0. The inequality ln(1/(1−x)) ≥ x is elementary. ∎

**解釈。** 「刺激の貧困」で問題になる**不在**は、統合モデルのもとで期待される件数 λ が分割の費用 Δκ を超えるときだけ証拠になる。期待される件数が少なければ、不在は情報を持たず、汎化（H）が選ばれる。期待件数が多いのに観測されなければ、回避（C）が選ばれる。同じ式が「一般化する」と「一般化しない」の両方を決める。

**合成実験での検査**（`10` §1.3、探索的 v2）：Δκ ≈ 24 ナットのモデルで、選択の符号長差は λ = 0.1〜8 で +15〜+24（H）、λ ≈ 20 で +4（H）、λ = 60 で −22（C）となり、Δκ − λ にほぼ一致した。

## 2. 実データへの接続（`09`、精度補正済み）

二つの枠（平叙文の主語、極性疑問の主語）と「複雑主語」の値を、「助動詞を含むか」で分割するかどうか。

| 量 | 推定（95% 区間は精度の不確かさのみ） |
|---|---|
| 平叙文：助動詞を含む複雑主語 n₁(DECL) | 65.7 [53.4, 75.0] |
| 平叙文：助動詞を含まない複雑主語 | 507.9 [436.0, 552.8] |
| 極性疑問：助動詞を含まない複雑主語 | 28.0 [15.8, 43.1] |
| 極性疑問：助動詞を含む複雑主語（決定的） | 1（全数判定） |
| 統合モデルでの期待件数 λ | 3.62 [1.95, 5.84] |
| 分割の利得 Γ（k = 1 の実測） | 1.18 [0.26, 2.68] ナット |
| 同（仮に k = 0 だったら） | 3.32 [1.83, 5.26] ナット |
| 分割の費用 Δκ = ½ ln N + ln 5 | 4.81 [4.74, 4.85] ナット |

結論 [EXPERIMENT ONLY ではなく、定理 R に実測値を代入した計算。ただし再現率と標本の代表性は未補正]：**Γ < Δκ なので、英語の子ども向け発話は「助動詞を含む複雑主語は疑問文に来ない」という回避（C）の証拠にならない**。決定的な例が 0 件だったとしても、ほぼ同じ結論になる（Γ 3.3 < 4.8。区間の上端 5.26 は費用を上回るので確実ではない）。
極性疑問に決定的な例が少ないこと（自動抽出 7、真は 1）は、(i) 複雑主語そのものが疑問文で平叙文の約 1/7 に減ること（ρ_noaux = 0.138 [0.077, 0.215]）、(ii) 複雑主語のうち助動詞を含むものが約 1 割であること、の二つで説明できる。これを除いた残り（κ = ρ_aux / ρ_noaux = 0.28 [0.17, 0.51]）は Poisson の下で偶然の範囲にある（P(X ≤ 1 | λ) の中央値 0.12、区間 0.02〜0.42）。

## 3. 一致の量

| 証拠 | 大人の発話 1 万件あたり | 性質 |
|---|---|---|
| 平叙文で主語の主要部と後ろの名詞の数が異なり、動詞が数を区別する（直接の診断） | 1.40 | 頭 vs 最近接を直接区別 |
| 疑問文（wh・極性）と存在文で同じ不一致 | 2.06 | 非診断（最近接 = 頭）。定理 U で平叙文へ移送 |
| 決定的な極性疑問（前置） | 0.018 | 直接の診断 |

一致の直接証拠は前置の約 80 倍ある。**英語の主語・動詞の一致（頭 vs 最近接）は、この資料では強い刺激の貧困の事例ではない**。ただし (i) 量化的な主語（a lot of N）では動詞が補部と一致するのが普通で、これは学習者にとって反例に見える（`09`）、(ii) 主要部の前の名詞（複合語・所有格）は fn も否定する、という複雑さがある。

定理 U2 の差の大きさ：Q/存在文の不一致 t 件が単純主語のセル（大きさ n_c）に混ざると、ln の不利は t ln(n_c/t) 以上。t ≈ 113、n_c は数千のオーダーなので、数百ナットになる（概算。n_c は数えていない）。

## 4. Round 3 W1 の訂正 [PROVED（式）]

(a) と (b) が同じ発話で起きうるとき、独立同分布の N 発話で両方を 1 回以上観測する確率は
 1 − (1−α)^N − (1−β)^N + (1 − α − β + γ)^N（γ = 同じ発話で両方が起きる確率）。
Round 3 の式は γ = 0 の場合。実測：極性の (a) 84 件のうち 11 件、全疑問の (a) 224 件のうち 19 件が (b) も満たす（自動抽出）。γ は α の 5〜13% 程度で、Round 3 の数値結論（N = 2,500 でほぼ 1）は変わらない。精度補正後の極性 (a) は約 50 件 [38, 62]（Round 3 の「約 63」は全疑問の精度を流用した仮の値だった）。

## 5. 分離について

- 指数対多項式の分離は**示していない**。定理 R の閾値は線形（λ と Δκ の比較）。
- 一致では、一様性の有無で「Q/存在文の証拠が使える／使えない」が分かれ、分割学習者は平叙文の直接証拠を待つ必要がある。待ち時間の比は直接証拠の率 1.40 と、直接＋非診断の率 3.46（いずれも 1 万発話あたり）の比で、約 2.5 倍。定数倍であり、指数ではない。
- 前置では、一様学習者は (E-fr1)(E-fr2) を待てばよい。分割学習者は決定的な例を待つ。率の比は約 28（Q の複雑主語）対 1（決定的）で、約 1.5 桁。

---

<!-- file: 09_CORPUS_AUDIT.md -->
# 09 コーパス監査（UD-English-CHILDES silver）

研究者側の計数だけ。学習者には UD 解析を与えない。手作業の判定は Claude 1 名によるもので、**独立した人間の検証ではない**。判定記録は `code/manual_audit_r4.md`。

## 1. 資料と単位

- silver `c313f5f`（CC BY-SA 4.0）。再配布はしない（コードと集計値のみ）。
- 11 ファイルのうち複数がコーパス全体の重複を含む。sent_id で重複を除いた（379,442 件。本文の不一致 0）。
- 大人の発話 549,010（Kuczaj 16,115、Brown 55,757、Weist 47,450、Braunwald 16,395、Providence 174,777、Thomas 238,516）。
- 子の識別子はない。クラスタ = (コーパス, 直近の Target_Child の月齢) で 1,833 個（録音場面の近似）。
- **録音された発話量**であって、子が実際に聞いた発話量ではない。コーパスによって録音の密度が大きく異なる（Thomas は高密度）。

## 2. 事前固定と事後の変更

| 版 | 内容 | 状態 |
|---|---|---|
| v1 | `code/corpus_r4.py` の docstring（commit 9c802ed、実行前） | 事前固定 |
| バグ修正 | 月齢 'nan' の処理（実行時エラー。定義は変えていない） | 修正 |
| v2 | 不一致を「主要部の後の名詞」（MMPOST）と「主要部の前だけ」（MMPRE）に分けた。v1 の結果を見て、ヒットの大半が複合語・所有格（最近接の名詞が主要部そのもの）だと分かったため | **探索的** |
| 追加標本 | DECL_CX_NOAUX の精度標本（seed 20261205） | **探索的** |

## 3. 結果（大人）

### 3.1 主語の型と節の型（自動抽出）

| 節 | 総数 | 代名詞 | 単純 | 複雑・Aux なし | 複雑・Aux あり | その他 |
|---|---:|---:|---:|---:|---:|---:|
| 極性疑問 | 57,732 | 54,586 | 2,452 | 101 | 7 | 586 |
| wh 疑問 | 33,347 | 24,510 | 7,315 | 698 | 93 | 731 |
| 平叙文 | 142,860 | 128,314 | 11,691 | 582 | 85 | 2,188 |
| 存在文 | 440 | 58 | 201 | 124 | 17 | 40 |

### 3.2 精度（手作業判定）と補正後の推定

| セル | 自動 | 判定 | 精度 [Wilson 95%] | 補正後（Jeffreys 事後の 95%） |
|---|---:|---|---|---|
| 極性・複雑・Aux あり（決定的） | 7 | 全数 | 1/7 | **1**（"Is the ball you were speaking of in the box with the bowling pin?"） |
| 極性・複雑・Aux なし | 101 | 40 | 11/40 = 0.28 [0.16, 0.43] | 28.0 [15.8, 43.1] |
| 平叙文・複雑・Aux あり | 85 | 40 | 31/40 = 0.78 [0.62, 0.88] | 65.7 [53.4, 75.0] |
| 平叙文・複雑・Aux なし | 582 | 40 | 35/40 = 0.88 [0.74, 0.95] | 507.9 [436.0, 552.8] |
| 平叙文・主要部の後に不一致の名詞（MMPOST） | 146 | 40 | 21/40 = 0.53 [0.38, 0.67] | 76.6 [54.3, 98.3]、判定 21 件はすべて主要部と一致 |
| wh 疑問・MMPOST | 112 | 40 | 33/40 = 0.83 [0.68, 0.91] | 92.2 [77.2, 103.0]、すべて主要部と一致 |
| 極性疑問・MMPOST | 28 | 全数 | 8/28 | 8、すべて主要部と一致 |
| 存在文・MMPOST | 20 | 全数 | 13/20 | 13、すべて主要部と一致 |
| 極性・前置副詞節（Round 3 の (a)） | 84 | 40 | 24/40 = 0.60 [0.45, 0.74] | 50.4 [37.6, 62.2] |

自動抽出で「最近接と一致」と分類されたもの（平叙文 MMPOST の 49 件など）は、判定標本では量化的な主語（a lot of N, the rest of N）・等位主語・解析誤りだった。**判定した範囲で、大人の発話に attraction の誤りは見つからなかった**（標本 21 件中 0 件。誤りの率の上限を言うには標本が小さい）。

主要部の前の不一致（MMPRE：複合語・所有格。例 "Golf balls are", "Mummy's eyes are"）は平叙文で 222 件抽出され、自動分類で 214 件が主要部と一致した（精度は判定していない）。これは「最初の名詞と一致」を否定する非診断データ。

### 3.3 比（セッション・クラスタのブートストラップ、自動抽出の値）

ρ_aux = 0.204 [0.065, 0.385]、ρ_noaux = 0.429 [0.337, 0.525]、κ = 0.475 [0.148, 0.921]。
精度補正後（`code/corrected_rates_output.txt`）：ρ_noaux = 0.138 [0.077, 0.215]、ρ_aux = 0.038 [0.033, 0.047]、κ = 0.28 [0.17, 0.51]、統合モデルでの期待件数 λ = 3.62 [1.95, 5.84]。この区間は精度の不確かさだけで、クラスタと再現率の不確かさを含まない。

### 3.4 再現率

極性疑問で主語を代名詞・単純・その他と分類した 6 語以上の発話 49,382 件から 60 件を無作為に判定し、取りこぼした複雑主語は 0 件だった（上限は約 5%。件数では約 2,500 まで否定できず、情報は乏しい）。Round 3 の再現率探索で見つけた決定的な例は、今回の抽出に含まれていない。決定的な例の真の数は 1 より多い可能性がある。

## 4. 年齢別の累積（自動抽出、近似の月齢）

| 月齢 < | 極性疑問 | 平叙文 | 極性・複雑・Aux なし | 極性・複雑・Aux あり | 平叙文・複雑・Aux あり | 平叙文 MMPOST | 極性 MMPOST | wh MMPOST | 存在文 MMPOST |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 24 | 3,879 | 13,711 | 7 | 0 | 5 | 12 | 4 | 13 | 1 |
| 36 | 33,602 | 84,653 | 61 | 3 | 51 | 82 | 15 | 70 | 14 |
| 48 | 48,920 | 121,250 | 85 | 6 | 71 | 127 | 20 | 101 | 16 |
| 60 | 57,458 | 142,150 | 101 | 7 | 85 | 146 | 28 | 112 | 19 |

**限界**：月齢は「直前の Target_Child 発話の月齢」で近似した。コーパスごとに録音期間が違うので、この表は**録音の累積**であり、一人の子の累積経験ではない。子ども別の表は作れない（識別子なし）。獲得年齢の推定はしない。

## 5. 限界のまとめ

英語の 6 コーパスのみ。silver は自動解析。判定は 1 名。再現率は未推定。量化的・等位の主語の扱いで一致の計数は大きく変わる。録音量と実際の経験量の違い。gold は silver と重なるので独立の観測として数えていない。

---

<!-- file: 10_EXPERIMENTS.md -->
# 10 実験

## 0. 事前固定（実行前に commit。研究内部の事前固定であり、外部の事前登録ではない）

### 0.1 世界 𝔄（合成。自然言語の証明には数えない）

語彙は互いに素：the；単数名詞 N_s = {key, boy, dog, cup}、複数名詞 N_p = {keys, boys, dogs, cups}；前置詞 {of, on}；関係詞 that；Agr_s = {is}、Agr_p = {are}、数に中立な can；述語 Pred = {here, red}；過去形の他動詞 Vt = {saw}。

```
NP_n → the N_n | NP_n PP | NP_n RC_n          PP → P NP_m        (m は任意)
RC_n → that Agr_n Pred | that NP_m Vt          （主語関係節は先行詞と一致。目的語関係節は過去形で数に中立）
DECL : NP_n Agr_n Pred .        Q : Agr_n NP_n Pred ?        OBJ : I saw NP_m .        EXIST : there Agr_n NP_n .
```
枠（frame）は文の端に固定された文脈：DECL (ε, a p .)、Q (a, p ?)、OBJ (I saw, .)、EXIST (there a, .)。充填部（filler）はその間の文字列。**学習者には構文木・品詞・主語の位置・平叙文と疑問文の対応を与えない**。与えるのは文字列だけ（O0）。名詞の数は、単純な主語 "the n" の後にどの Agr が来るかから学習者自身が求める（O0 から導出。未知語の数も単純な文脈から得る）。

診断集合：D_Q = 主語が Agr を含む（主語関係節を含む）疑問文。D_A = 主語の先頭名詞と最後の名詞の数が異なる平叙文（Agr ∈ {is, are}）。

### 0.2 学習者（確率的な枠クラスモデル、PFM）

充填部 u の特徴ライブラリ F = {fn（最初の名詞の数）, ln（最後の名詞の数）, cx（"the N" より長い）, ax（Agr を含む）, th（that を含む）}。モデルは特徴の部分集合 χ ⊆ F（u の値 = その特徴の組）と、各群 g ∈ {DECL, Q, OBJ, EXIST} について
- 課題 T1（一致）：P(Agr = a | g, χ(u))、
- 課題 T2（枠の選択）：P(g | χ(u))
の多項分布。
- **一様（uniform）モデル**：T1 と T2、すべての群で同じ χ。
- **分割（split）モデル**：群ごとに別の χ_g（T1 用）と、T2 用の χ_0 を選ぶ。
符号長 = 負の対数尤度（最尤推定）＋ 構造費用（選んだ特徴 1 個につき ln|F| ナット、分割モデルは群ごとに数える）＋ パラメタ費用（観測のあるセルの自由パラメタ数 × ½ ln n）。最小の符号長のモデルを選ぶ。同点はすべて報告する。予測：観測のないセルは、そのセルの値をもつ充填部が他の群で示す分布ではなく、**同じセル**の推定値で予測し、セルが空なら「未定（tie）」とする。

### 0.3 条件（依頼書 §8 に対応。数は合成データの件数）

基本データ：単純主語の DECL 1,000、Q 500、OBJ 300（両数、名詞は均等）。

| 条件 | 追加データ |
|---|---|
| C0 | なし |
| C1 | 複雑主語（PP・目的語関係節・主語関係節）を数が一致する形で DECL に 60（うち Agr を含むもの 15）、OBJ に 60（数の不一致を含む）。Q の複雑主語は Agr を含まず数が一致するもの 6 |
| C2 | C1 ＋ 数が不一致の複雑主語を Q に 8、EXIST に 4（いずれも頭の名詞と一致） |
| C3 | C2 と同じ。ただし名詞の数を与える（O1 型の手掛かり。名詞の数の学習を省く） |
| C4 | C2、分割モデルのみ |
| C5 | C2、一様モデルのみ |
| C6 | C2 ＋ 診断例：D_A を 4、D_Q を 1 |
| C7 | oracle（正解の規則で予測） |

目標を入れ替えるため、D_A の診断例だけを入れる C6a と、D_Q の診断例だけを入れる C6q も実行する。

### 0.4 評価

テスト：訓練に出ない組合せ（深さ 2、名詞の組合せ未出現、名詞 cup/cups は訓練で単純主語にしか出ない）。
- 一致：D_A の各文で予測した Agr が頭の名詞と一致（head）／最後の名詞と一致（nearest）／未定。
- 前置：D_Q の各充填部について Q 枠の確率が正（H として生成）か 0（C：回避）か。L 型の疑問文（最初の Agr を前置）が生成されるか。
- 選ばれた χ、符号長、次点との差。

閾値実験（定理 R の検査）：C2 で、Agr を含む複雑主語の DECL 観測数 n_ax ∈ {5, 15, 40, 100, 300} と、複雑主語の Q/DECL 比 ρ ∈ {0.05, 0.14, 0.4} を変え、ax を χ に含める（C を選ぶ）かどうかを記録する。乱数 seed 20261204、各 5 回。

## 1. 結果 [EXPERIMENT ONLY：合成データ。自然言語の証明には数えない]

実行：`python3 code/pfm_experiment.py > code/pfm_experiment_output.txt`（seed 20261204, +1, +2）。テストは D_A 200 文、D_Q 200 充填部。

**事後の変更（実行後）**：(i) 一様モデルで同点のモデルが複数あるとき、最初の一つだけで予測していた（バグ）。全同点モデルの予測を報告するよう修正した。(ii) 閾値実験に v2 を追加した（後述）。

### 1.1 一致（D_A）と前置（D_Q）

| 条件 | 一様モデル（B_U） | 分割モデル |
|---|---|---|
| C0（単純主語のみ） | 未決定（{fn} と {ln} が同点。3 seed とも） | 未決定（同点） |
| C1（＋複雑主語、一致する数のみ） | seed 0：未決定（同点）。seed 1, 2：χ = (fn, ln) が選ばれ D_A のセルが空 → 未決定 | 未決定 |
| C2（＋疑問文・存在文の不一致） | seed 0：**{fn} が唯一（差 3.65 ナット）→ 主要部 200/200**。seed 1, 2：(fn, ln) → 未決定 | 未決定（DECL の読み出しが同点） |
| C3（C2 ＋ 名詞の数を与える） | C2 と同じ | C2 と同じ |
| C4（分割のみ） | — | 未決定 |
| C5（一様のみ） | C2 と同じ | — |
| C6（診断例あり） | 主要部 200/200（差 11〜16 ナット） | 主要部 200/200 |
| C6a（D_A の診断例のみ） | 主要部 200/200 | 主要部 200/200 |
| C6q（D_Q の診断例のみ） | C2 と同じ | C2 と同じ |
| C7 oracle | 主要部 200/200、H 200/200 | — |
| D_Q（すべての条件） | H 200/200（L・C は 0） | H 200/200 |

読み方：
- **一致**：分割モデルは診断例（C6/C6a）がない限り決まらない（定理 U4 の実例）。一様モデルは C2 で、疑問文・存在文の不一致から平叙文の主要部一致を導くことがある（seed 0）。seed 1, 2 では、χ に (fn, ln) を含めるモデルが選ばれた。不一致の充填部は目的語位置に多く現れるのに平叙文の主語には一度も現れないので、この不在を枠分布（課題 T2）が「不一致の主語は平叙文に来ない」と学習したためである（定理 R の一致版）。一つの χ を二つの課題で共有した事前固定の設計がこれを起こした。`06` の理論では読み出しを課題ごとに分け、二つの効果を分離した。
- **前置**：この実験の設定（λ が小さい）では、すべての条件で H。L は端の分解と充填部の特徴から生成されない（仮定 X を実装上は「充填部は観測された名詞句の型」として満たしている）。

### 1.2 閾値実験 v1（事前固定）

ax で分割（C）するかどうか。v1 は目的語位置の ax 充填部の数を固定したため、ax 充填部の枠分布が Q 以外でも他の複雑主語と違ってしまい、n_ax が小さいと C が選ばれる交絡が生じた（出力の rho=0.05, n_ax=5 → C 5/5 など）。v1 は定理 R の検査になっていない。

### 1.3 閾値実験 v2（探索的、v1 を見たあとに追加）

目的語位置の ax 充填部を n_ax に比例させ、違いを Q 枠の不在だけにした。

| ρ | n_ax | λ | 選択（5 seed） | 符号長差（ax あり − なし、seed 0） |
|---:|---:|---:|---|---:|
| 0.05 | 5 | 0.12 | H 5 | +23.9 |
| 0.05 | 300 | 7.5 | H 5 | +15.4 |
| 0.14 | 100 | 7.0 | H 5 | +14.6 |
| 0.14 | 300 | 21.0 | H 5 | +5.3 |
| 0.4 | 40 | 8.0 | H 5 | +16.7 |
| 0.4 | 100 | 20.0 | H 5 | +3.8 |
| 0.4 | 300 | 60.0 | **C 5** | **−22.1** |

符号長差はおおむね Δκ − λ（Δκ ≈ 24 ナット）で、定理 R の予測と合う（全行は出力ファイル）。

## 2. 限界

- 合成の 𝔄 は述語が 1 語で、端の分解が自明。一般の英語にはそのまま当てはまらない。
- 特徴ライブラリは 5 個で、全部分集合（32）を列挙した。ライブラリの外の読み出しは調べていない。
- 名詞の数は単純主語から学習したが、名詞であること（the の直後）は実装上の前提。
- ニューラルモデルは使っていない。


---

<!-- file: 11_ADVERSARIAL_REVIEW.md -->
# 11 敵対的監査

同じモデル・同じセッションによる自己監査であり、**独立した査読ではない**。

## 数学者の観点

1. **量化**：定理 U・A・R は、𝔄 と PFM 族（読み出しライブラリ F、BIC 符号）について、すべての有限訓練集合について述べている。U2 の差の下界は観測ごとの量で、漸近的な仮定はない。定理 R は ML 推定についての恒等式で、近似は k = 0 の場合の不等式だけ。
2. **仮説クラスの閉包**：F は 5 個の文字列関数に固定した。F の外（たとえば「主要部」を構造から計算する関数、深さを数える関数）は調べていない。必要性（`07`）は F の中でのもの。**仮説空間の外での必要性は主張しない**。
3. **隠れた oracle**：仮定 X（充填部クラス）は L の除外に使う oracle である。これを外すと L も許容される（N-X）。主結果のうち仮定 X に依存するのは「L を生成しない」の部分だけで、一致の移送と H/C の選択は依存しない。
4. **計算不能な最適化**：使っていない。全部分集合の列挙（32）と多項分布の最尤推定だけ。
5. **有限実験の外挿**：実験は合成データの例示で、定理の証明は文字列の性質（Lemma 1, 2）と尤度の恒等式による。
6. **最弱の B**：示していない。比較不能な極小条件の組（Pareto 型）として述べた。

## 理論言語学者の観点

7. **階層構造を定義に埋め込んでいないか**：埋め込んでいる部分がある。(i) 端の分解（Lemma 2）は述語が 1 語の 𝔄 で成り立つ性質で、英語では主語の右端の同定が問題になる。(ii) 仮定 X は名詞句という構成素の集合そのもの。(iii) 𝔄 では主要部が最初に来るので、fn が主要部を読む。英語の複合名詞では fn は主要部ではない（MMPRE の実測が fn を否定する）。**今回の結果は「構造的な規則の選択」ではなく、「構成素の境界がわかっているときに、枠をまたいだ一様性がどの読み出しを選ぶか」の結果**である。
8. **診断規則が本物の構造依存性か**：一致の主要部 vs 最近接は本物の構造依存性の対比。ただし実データでは量化的な主語・等位主語が反例に見え、それを扱っていない。
9. **自然言語の曖昧性・用法・意味・処理**：扱っていない。attraction は処理の現象としても説明されており、今回の能力の水準の予測と直接は比べられない。
10. **POS 論争の藁人形化**：「直接証拠が必要」という立場を単純化している面がある。生成文法側の議論（構造依存性は規則の形式の制約）は、今回の B_X・B_R の部分に対応する。今回の結果はそれを否定していない。
11. **既存のベイズ説明より強いか**：Perfors らは文法の種類を比較した。今回は (i) 不在の期待件数の閾値を明示し、(ii) 二つの現象に別々の選択問題として同じバイアスを適用し、(iii) 実データの量を定理に代入した。ただし Perfors らの階層文法も「同じ NP を疑問文と平叙文で共有する」点で B_U と似た効果を持つ。違いは定量的で、質的な飛躍ではない。

## 学習理論の観点

12. **訓練分布と診断分布**：PAC の保証は使っていない。定理は「選ばれるモデルが何を予測するか」で、分布の仮定は定理 R の数値（Poisson 的な解釈）だけ。
13. **共有の候補世界を定義で有利にしていないか**：分割モデルには群ごとに特徴の費用を数えたので、分割は費用の点で不利。ただし U4 の同点は尤度の完全一致によるもので、費用の扱いに依存しない。
14. **データ量と符号長の混同**：定理 R は両者を同じ単位（ナット）で比べる。λ は件数、Γ は情報量で、Γ ≥ λ（k = 0 の場合の近似）。
15. **学習器依存の下界**：U4（分割学習者は決まらない）は PFM の分割学習者についての下界で、すべての学習者には一般化しない。

## 新規性・再現性

16. **ラベル**：Lemma 1, 2、定理 U（U1–U4）、定理 A（A1, A2）、定理 R、`07` の必要性の各項は [PROVED IN THIS RUN]。いずれも初等的な証明（尤度の恒等式とエントロピーの不等式）。定理 R は多項分布のモデル選択でよく知られた恒等式の応用で、**恒等式そのものは既知**（[KNOWN]）。新しいのは、それを POS の不在の問題に当てはめ、実データの量を代入したこと。
17. **(N-M∃)**：代入可能言語が一致を表せないことは、Clark & Eyraud の文献で既知の可能性が高い（未確認）。
18. **コードの再現**：`corpus_r4.py`, `sample_extra.py`, `corrected_rates.py`, `theoremR_corpus.py`, `pfm_experiment.py` を最後に再実行し、出力が一致することを確認する（`00` に記録）。
19. **事後の変更**：コーパスの v2（MMPOST/MMPRE）、追加の精度標本、実験のバグ修正と閾値実験 v2、理論で χ を二つに分けたこと。すべて記録した。
20. **判定者**：1 名の AI。精度・再現率の数値は第三者の再判定で変わりうる。

## 監査の結論

- 正しいと判断する主張：定理 U・A（仮定 X つき）・R は PFM の中で正しい。実データでは λ が小さく、不在は回避の証拠にならない（点推定でも区間でも、分割の費用を下回る）。英語の一致は頭 vs 最近接の水準では強い POS の事例ではない。
- 誇張の危険がある主張：「同じ原理で二つの現象を説明した」。正確には、**同じ種類の一様性制約と同じ選択規則が、二つの独立な選択問題に効く**。共通の内部表現（同じ HEAD）を示したわけではない。
- 最大の弱点：構成素の境界（仮定 X、端の分解）と主要部の同定を与えていること。ここに構造依存性の核心が残っている。

---

<!-- file: 12_LINGUISTIC_PREDICTIONS.md -->
# 12 言語学への帰結と予測

すべて将来の検証のための予測である。人間の実験は行っていない。人工言語の実験は倫理審査と同意を前提とする研究計画としてだけ示す。

## P1 不在が情報になる閾値（定理 R）[PROVED（モデル内）→ 経験的予測]

学習者は、ある構成が観測されないことを、統合モデルでの期待件数 λ がクラス分割の費用を超えるときだけ「その構成は許されない」の証拠として使う。
- 予測：人工言語で、助動詞を含む複雑主語の平叙文の量 n₁ と、複雑主語の疑問文の率 q を操作し、助動詞を含む複雑主語の疑問文を一度も示さない。λ ≈ n₁ q が小さい群は汎化（H）し、大きい群は回避（C）する。境界は n₁ と q の**積**で決まり、どちらか一方では決まらない。
- 競合理論との違い：Perfors らの型の比較は不在の期待件数を明示しない。「直接証拠が必要」という POS の古典的な立場では、どちらの群も汎化しない。項目ごとの平滑化だけを使う学習器では、n₁ によらず汎化しない。
- 英語の子ども向け発話：λ ≈ 3.6、Γ ≈ 1.2 ナット < 分割の費用。不在は回避の証拠にならない。

## P2 一致の枠間移送（定理 U）[PROVED（モデル内）→ 経験的予測]

一様な読み出しを持つ学習者では、主語が不一致の**疑問文・存在文**（"Where are the keys to the cabinet?"、"There's a puppy with spots"）が平叙文の主要部一致を支える。分割学習者では支えない。
- 予測：人工言語で、平叙文の不一致例を一切与えず、疑問文・存在文の不一致例だけを与える群と与えない群を比べる。一様学習なら前者だけが平叙文で主要部一致を選ぶ。
- 個人差の予測（観察研究）：子どもが聞く wh 疑問・存在文の不一致例の量が、平叙文の不一致例とは独立に、一致の判断（または産出）の成熟と相関する。今回の資料には子の識別子がないので検証できなかった。

## P3 移送の向きの非対称 [CONDITIONAL]

前置では平叙文（と目的語位置）が非診断の証拠で、疑問文が診断。一致では疑問文・存在文が非診断で、平叙文が診断。同じ一様性が逆向きに働く。
- 予測：疑問文をほとんど聞かない入力（極端な例：疑問文を省いた人工言語）では前置の汎化は可能（平叙文から充填部クラスがわかるので）だが、C の回避と区別するために「助動詞を含まない複雑主語の疑問文」が必要（E-fr2）。一致の Q/存在文移送は、平叙文の直接証拠がある英語では見えにくい。

## P4 型ごとの上書きと attraction の型（定理 U3）[CONJECTURE]

上書き（型 T では最近接の読み出し）は、T 型の不一致主語が非診断の枠に現れれば反証される。予測：疑問文・存在文で不一致の例が少ない修飾の型ほど、能力の水準での読み出しが固まらず、attraction が強く出やすい。成人の産出研究では関係節と前置詞句のどちらで attraction が強いかに論争がある（`02`）。子ども向け発話での型ごとの非診断データの量（今回は型別に数えていない）が、この論争の説明変数になりうる。成立条件：attraction が能力の読み出しの不確かさに由来する場合に限る。処理（記憶検索）に由来するなら、この予測は成り立たない。

## P5 島制約（`05` §8）[CONDITIONAL]

閾値学習者が島を学べるのは λ_island > 分割の費用のときだけ。子ども向け発話で名詞句の内部からの抽出が稀なら、この学習者は島を学べず、島には別のバイアスが要る。λ_island の測定（空所の注釈）が次の実証課題。

## 根本問題への回答（依頼書 §9）

1. **生得的な言語固有の制約が必要か**：この PFM の範囲では、前置と一致の両方に十分な条件は、(B_U) 枠をまたいだ一様性、(B_M) クラス水準の合併と MDL、(B_R) 正しい読み出しを含むライブラリ、(B_X) 充填部クラスの同定、の四つ。B_U と B_M は言語に固有でない一般的な原理として書ける。B_R と B_X には、名詞句の主要部と境界という言語の構造が残る。**数学的に必要であること**は、どれかを外すと同じデータに整合する反モデルがある、という意味である。それが**生得的**かどうか（進化・心理）は、この結果からは決まらない。
2. **一つの現象か、共通の原理か**：二つの独立な選択問題（一致の読み出し、枠の選択）に、同じ種類の制約（B_U）と同じ選択規則（B_M）が効く。島制約には同じ原理は（λ_island が小さければ）効かない。
3. **どの経験がないと失敗するか**：一致では、疑問文・存在文の不一致例（または平叙文の直接例）。前置では、助動詞を含まない複雑主語の疑問文と、助動詞を含む複雑主語の平叙文。さらに、不在が情報にならない程度の希少さ（λ < Δκ）。いずれも子ども向け発話で数えられる量にした（`09`）。
4. **競合理論と異なる予測**：P1（積 n₁q による閾値）、P2（Q/存在文から平叙文への一致の移送）。いずれも人工言語や個人差の研究で反証できる。
5. **残る実証**：主語の境界と主要部の同定（B_X, B_R）を文字列から得る仕組み。子ども別の入力量。理解と産出の区別。英語以外の言語。

---

<!-- file: 13_FINAL_DECISION.md -->
# 13 評価と判定

点数は主観評価であり、成功確率ではない。

## 1. 採点

| 項目 | 配点 | (i) 証明済みのみ | (ii) 次の旗艦が成功した場合 | (iii) 継続の妥当性 |
|---|---:|---:|---:|---:|
| 根本問題への回答 | 30 | 18 | 23 | 20 |
| 実現象への説明力・検証可能性 | 25 | 17 | 19 | 17 |
| 数学的定理の強さ | 20 | 8 | 14 | 11 |
| 新規性 | 15 | 9 | 11 | 10 |
| 実現可能性 | 10 | 8 | 6 | 7 |
| **合計** | 100 | **60** | **73** | **65** |
| 前回（Round 3） | | 54 | 68 | 60 |

理由：
- (i) 根本問題：構文木を与えない O0 の設定で、二つの現象について必要な要素（B_U, B_M, B_R, B_X）と、経験の種類（E-agr, E-fr1, E-fr2）と量（λ < Δκ）を分けて示した。実データで「不在は回避の証拠にならない」ことを定量化した。ただし B_X と主要部の同定は仮定のまま。
- (i) 現象：一致を第二の現象として形式化し、英語では強い POS の事例ではない（直接証拠が前置の約 80 倍）と実測で判定した。予測 P1・P2 は反証可能。
- (i) 数学：恒等式とエントロピーの不等式による初等的な定理で、仮説クラスは有限のライブラリ。強さは中程度以下。
- (i) 新規性：不在の閾値を POS に当てはめた実測（λ ≈ 3.6）と、一致の枠間移送の定式化は、今回の検索の範囲では先行研究に見当たらない。定理 R の恒等式自体は既知。
- (ii) は `14` の命題（端の分解と仮定 X を外す）が成功した場合。

## 2. 依頼書の成功基準との対応

| 基準 | 達成 |
|---|---|
| 最低成功：B1–B3 のいずれかで小 DSL を越えた定理または非自明な反例 | 達成（定理 U, R、必要性の反モデル群。O0 で構文木なし） |
| 最低成功：正解木なしの学習設定での情報会計 | 達成（`04` §2、`05` §5） |
| 最低成功：独立した第二現象の形式化と予測 | 達成（一致。P2） |
| 強い成功：共通の帰納バイアスの実質的な必要性と構成的な十分性が同じモデルで成立 | **部分的**。PFM の中では成立（`07`）。ただし仮定 X を含み、仮説空間の外の必要性はない |
| 強い成功：主要な観測パラメタをコーパスで裏づけ | 達成（λ、Q/存在文の不一致、直接証拠の率） |

## 3. 判定：**条件付き GO**

- GO の三条件のうち、正解埋め込みでない定理（一致の移送は正解を埋め込んでいない。前置の L の除外は仮定 X に依存）、一次文献にない実測（ρ, λ, 一致の移送データ）、独立した予測（P1, P2）は満たす。
- 「条件付き」とする理由：構造依存性の核心（構成素の境界と主要部）が仮定 X と端の分解に残っている。次の命題はそこに絞れる（`14`）。
- 方向転換はしない：O1–O4 で崩れた点（定理 M による定数差）は、定理 R の閾値という形で積極的な結果に変わった。

## 4. TCS #1 との比較

TCS #1 は一般の言語クラスについての学習可能性定理で、数学の一般性と完成度は今回より明らかに上。今回の成果は、言語学の問い（POS）への直接性、二つの現象、実データの定量的な接続で TCS #1 にない価値を持つが、**数学の強さでは及ばない**。TCS #1 と同等以上の独立した代表的成果になるには、`14` の命題（主語の境界を文字列から同定し、仮定 X を外す）が一般の文法族で証明される必要がある。現時点では「同等以上」とは言えない。

---

<!-- file: 14_NEXT_PROMPT.md -->
# 14 次に証明すべき唯一の命題

## 命題 X★（主語の境界の分布的同定と、一様性による移送の結合）

**成立すれば何が変わるか**：今回の結果で構造依存性の核心として残ったのは、(i) 主語（充填部）の右端がどこか、(ii) 充填部クラス X が何か、の二つ（仮定 X、端の分解）。X★ が成り立てば、前置・一致の両方について、**構文木も対も与えない正例の文字列だけ**から、一般的な原理（枠の一様性と MDL）で構造的な汎化が得られることになる。その場合、「構造依存性は生得の言語固有の制約か」という問いは、「主語と述語の境界を分布から同定できるか」という検証可能な問いに置き換わる。成り立たなければ、構造依存性の生得的な部分は境界の同定にあると特定できる。

**設定**：𝔄⁺ = 𝔄 の述語を任意長にした文法族（VP → Vi | Vt NP | Vc that S₀、述語の内部にも名詞句・関係節）。平叙文・極性疑問・目的語・存在文の 4 種の文。観測は O0 の正例のみ。

**主張**：次の性質をもつ学習器 𝒜 が存在する。
1. 𝒜 は文 s を左右の二つのクラス（主語 X、述語 Y）に分ける分解 s = x · a · y（a ∈ Agr）を選ぶ。分解の候補は「X の文字列 × Agr × Y の文字列」で、X と Y は、文頭・文末の有限個の文脈の交差表から Galois 閉包で求める（Round 2 の定理 A の一般化）。
2. 訓練が、(E-fr1)(E-fr2)(E-agr) と、述語側の対応する条件（目的語位置の複雑名詞句、述語内の関係節）を満たす有限集合 S を含むとき、𝒜 の X は L(NP) と一致し、Y は L(VP) と一致する。
3. その X と Y の上で、今回の PFM（B_U, B_M, B_R）が定理 S の結論（D_A で主要部一致、D_Q で H）を与える。

**仮定**：語彙クラスは互いに素。主語の内部に Agr がある文（主語関係節）も、平叙文として訓練に入る（E-fr1）。複合名詞（主要部が最後）は含めない（含める版は次々回）。

**反例候補**：
- 主語関係節の Agr と主節の Agr の両方が分解の候補になる（"the boy that is red can swim" は x = "the boy that" + is + y と、x = "the boy that is red" + can + y の二通り）。前者の y = "red can swim" が Y に入らないことを、述語側の分布だけから示せるか。ここが L の除外の核心で、失敗すれば反例になる。
- 目的語関係節 "that the N saw" の内部の名詞句が、主語の候補として切り出される分解。
- 述語の内部の名詞句と主語の名詞句が同じクラスに入ることで、述語側の Agr の位置が曖昧になる場合。

**第一手**：𝔄⁺ の深さ ≤ 2 の部分で、文頭文脈 1 個・文末文脈 1 個（定理 A の形）による X と Y の閉包を正確に計算する（Round 2 の exp1 のコードを流用）。主語関係節を含む文で、正しい分解と L 型の分解の両方が閉包の条件を満たすかどうかを全列挙で確かめる。満たさなければ証明に進む。満たせば、その最小の反例を記録し、どの文脈を加えれば区別できるかを調べる。

## 保存状況

`00_PROGRESS.md` を参照（完全 SHA、push の成否、bundle と ZIP）。

---

<!-- file: code/README.md -->
# Round 4 code

| file | purpose | run | output |
|---|---|---|---|
| corpus_r4.py | pre-committed corpus definitions (v1, commit 9c802ed) + exploratory v2 (MMPOST/MMPRE) | `python3 corpus_r4.py <silver_dir>` | corpus_r4_output.txt |
| sample_extra.py | exploratory precision sample of DECL_CX_NOAUX (seed 20261205) | `python3 sample_extra.py <silver_dir>` | sample_extra_output.txt |
| manual_audit_r4.md | single-AI-rater judgments of the printed samples | — | — |
| corrected_rates.py | precision-corrected rates, rho, kappa, lambda, Poisson test | `python3 corrected_rates.py` | corrected_rates_output.txt |
| theoremR_corpus.py | Theorem R split gain vs BIC cost on corrected counts | `python3 theoremR_corpus.py` | theoremR_corpus_output.txt |
| pfm_experiment.py | PFM learner on synthetic O0 strings, conditions C0–C7, threshold v1/v2 | `python3 pfm_experiment.py` | pfm_experiment_output.txt |

Dependencies: Python 3 standard library only. corpus_r4.py imports Round 3's `data_audit.py` (`../../round3-emergence/code`).
Data (not redistributed; CC BY-SA 4.0): xiulinyang UD-CHILDES silver `c313f5f` (`silver_data/silver/UD-CHILDES_silver/*.conllu`).
UD parses are used only for the researcher's counting; no learner sees them.

---

<!-- file: code/manual_audit_r4.md -->
# Manual audit record (Round 4) — single AI rater (Claude), not independent human validation

Samples are the numbered items printed in corpus_r4_output.txt (seed 20261204) and sample_extra_output.txt (seed 20261205).
Criterion for "genuine" is stated per cell. ✗ items with the main reason.

| cell | n auto | sample | genuine | ✗ items (reason) |
|---|---:|---:|---:|---|
| POLAR_CX_AUX (polar Q, complex subject with AUX inside; aux-decisive) | 7 | all 7 | 1 (#6 "Is the ball you were speaking of in the box…") | 1 (predicate), 2 (predicate 'where'-clause), 3,4 (not inverted), 5,7 (tags) |
| POLAR_CX_NOAUX (polar Q, subject with post-head PP/RC, no AUX) | 101 | 40 | 11 (#1,2,3,5,12,27,28,29,32,34,35) | rest: subject is a pronoun/demonstrative with PP in predicate, tags, fragments |
| DECL_CX_AUX (declarative, complex subject with AUX inside a modifier) | 85 | 40 | 31 | 3 (subject 'I'), 8 (fragment), 9 (garbled), 11 (non-finite 'be'), 20 (tag), 22, 24 (parenthetical), 33 (left dislocation), 34 ('do' main verb) |
| DECL_CX_NOAUX (declarative, complex subject without AUX) | 582 | 40 (seed 20261205) | 35 | 7 (parenthetical), 8, 23 (coordination), 30, 36 |
| DECL_MMPOST (declarative, post-head mismatching noun, number-distinctive verb) | 146 | 40 | 21, all with the verb agreeing with the head | quantificational 'a lot of/the rest of' (4,9,11,13,19,24,26,29,31: verb agrees notionally with the complement — not head-diagnostic), coordination (1,3,14,17,25,32,34), garbled (8,15,40) |
| WHQ_MMPOST | 112 | 40 | 33, all agreeing with the head | 1, 3 (number-ambiguous noun), 16 (quantificational), 22, 25 and 37 (invariant "where's/what's" + plural), 40 |
| POLAR_MMPOST | 28 | all 28 | 8 (#7,9,10,13,20,25,26,28), all head-agreeing | rest: mismatching noun outside the subject, coordination, quantificational, tags, fragments |
| EXIST_MMPOST | 20 | all 20 | 13 (#1,2,3,5,9,10,11,12,14,16,17,19,20), all head-agreeing | 4, 15 (quantificational), 6, 7 (not existential), 8 (invariant there's + plural), 13, 18 |
| POLAR_PRE_ADVCL_NOTAG (Round 3 condition (a), polar only) | 84 | 40 | 24 | 9,11,12,16,20,28,40 (two juxtaposed questions), 17 (quotation), 21,22,25,29,31,37,38 (not a fronted adverbial + inverted main clause), 27 (fragment) |
| RECALL: POLAR clauses typed PRON/SIMPLE/OTHER with ≥ 6 tokens | 49,382 | 60 | 0 missed complex subjects | — (rule of three: miss rate < 5%, i.e. < ~2,500 misses in the pool; uninformative as an upper bound) |

---

<!-- file: code/corrected_rates_output.txt -->
```
POLAR_CX_AUX     genuine ≈     1.0  [   1.0,    1.0]
POLAR_CX_NOAUX   genuine ≈    28.0  [  15.8,   43.1]
DECL_CX_AUX      genuine ≈    65.7  [  53.4,   75.0]
DECL_CX_NOAUX    genuine ≈   507.9  [ 436.0,  552.8]
DECL_MMPOST      genuine ≈    76.6  [  54.3,   98.3]
WHQ_MMPOST       genuine ≈    92.2  [  77.2,  103.0]
POLAR_MMPOST     genuine ≈     8.0  [   8.0,    8.0]
EXIST_MMPOST     genuine ≈    13.0  [  13.0,   13.0]
POLAR_ADV_a      genuine ≈    50.4  [  37.6,   62.2]
rho_noaux (polar vs decl, complex subjects without AUX): [0.077, 0.138, 0.215]
rho_aux   (with observed decisive = 1):                [0.033, 0.0377, 0.0465]
kappa = rho_aux/rho_noaux (decisive = 1):               [0.171, 0.276, 0.513]
lambda = expected decisive polar Q under class-uniform rarity: [1.95, 3.62, 5.84]
P(X <= 1 | lambda) median over uncertainty: 0.124  (2.5%..97.5%: 0.020..0.419)
P(X <= 2 | lambda) median over uncertainty: 0.299  (2.5%..97.5%: 0.070..0.690)
per 10,000 adult utterances: decisive polar Q 0.018; DECL head-vs-nearest agreement diagnostics 1.40; Q-frame agreement (WHQ+POLAR+EXIST) 2.06
```

<!-- file: code/theoremR_corpus_output.txt -->
```
likelihood gain of splitting complex subjects by 'contains AUX' (nats), observed decisive k=1: [0.26, 1.18, 2.68]
same if the one decisive question had not been observed (k=0):                           [1.83, 3.32, 5.26]
BIC cost of the split: 0.5*ln(N) + ln|F| with |F|=5: [4.74, 4.81, 4.85]
point values: gain(k=1)=1.16 gain(k=0)=3.30
```
