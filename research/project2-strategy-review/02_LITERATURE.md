# 02 文献調査（2026-12-04）

凡例：読めた範囲＝**本文**／**abstract**（＋検索スニペット）／**書誌のみ**。本文を読んでいない文献の定理内容は、abstract・要約から読める範囲に限って書いた。未取得のものは未取得と書く。

## 0. 起点として確認したもの

| 文献 | 書誌 | 範囲 | 要点（今回の判断に効く部分） |
|---|---|---|---|
| Yoshinaka 2015, General perspective on distributionally learnable classes | MoL 14, pp.87–98, ACL W15-2308 | 本文（要約経由） | 署名（sorts）付き文法の一般枠組み。Thm 1：代入可能な Σ-言語は正例から極限同定。sort 情報は独立の資源として量化されていない。§8 に sort の有限細分の議論。**TCS #1 の定性的部分はこの特殊化と TCS #1 自身が認めている** |
| Clark–Eyraud 2007 | JMLR 8:1725–1745 | 書誌のみ（TCS #1 経由） | 代入可能 CFL の多項式同定 |
| Clark–Yoshinaka 2014 | Mach. Learn. 96:5–31, doi:10.1007/s10994-013-5403-2 | abstract | PMCFG の分布学習（正例＋所属質問）。正規言語を全部含み、CFL を全部は含まない部分クラス |
| Kanazawa–Yoshinaka 2021 | ICGI, PMLR 153:18–31 | abstract | 「双対」側（文脈集合）の一般化で、正例＋所属質問で学習できる CFL の階層 |
| Kanazawa–Yoshinaka 2023 | ICGI, PMLR 217:8–22 | abstract | 拡張正規表現による非終端の表現、より大きい CFL クラス |
| Shibata–Yoshinaka 2016 | TCS 620:46–72（ALT 2013 版あり） | abstract | 基本的分布性質を持つ CFG 部分クラスの**正例からの PAC 学習**（文字列分布に仮定） |
| Clark–Fijalkow 2020 | TACL 8:409–422, doi:10.1162/tacl_a_00323 | abstract | anchored PCFG の一致推定量（分布学習に基づく） |

## 案 A（有限帰納バイアス）に最も近い先行研究

| # | 文献 | 範囲 | 実際の結果 | 案 A との差 |
|---|---|---|---|---|
| A1 | Heinz 2010, String extension learning, ACL pp.897–906, P10-1092 | abstract | 文字列を有限の文法要素へ写す関数で定まるクラスでは、集合駆動・保守的な学習器が常に存在。新しい学習可能クラスの作り方 | 対象は主に正規以下。有限情報＝「文字列→有限集合」。案 A の observer は CFL 上の代入の可否を制御する。**有限情報が学習可能性を保証するという定性的骨格は既知** |
| A2 | Lambert–Rawski–Heinz 2021, Typology emerges from simplicity in representations and learning, J. Lang. Modelling 9(1):151–194 | 本文（要約経由） | 4 種のオンライン学習器×モデル署名で下位正規クラスの格子。空間・時間コストで「安く学べるクラス」を特定し、類型がそこに集まると**予測**（定理ではなく予測と明記） | 「学習資源のコストが類型を説明する」という論法そのものが既存。案 A がこの論法を CFL で行うなら、何が新しいかを明示する必要がある |
| A3 | Jardine–McMullin 2017, Efficient learning of TSL_k languages, LATA, doi:10.1007/978-3-319-53733-7_4 | abstract＋二次言及 | tier（有限の射影情報）を**未知**としても TSL_k を多項式時間・定数サイズの正例標本で学習。tier 既知なら線形、未知なら二次（Lambert 2021 系の言及） | **「固定 observer vs 学習する observer」の正規言語版は既に解かれている**。案 A の問 3 の CFL 版との差は、CFL・代入の可否・特徴データ長 |
| A4 | Baxter 2000, A model of inductive bias learning, JAIR 12:149–198, doi:10.1613/jair.731 | abstract | 関連タスクの環境から仮説空間（バイアス）を学ぶ PAC 型モデル。多タスク学習による汎化の改善の上界 | バイアス学習の一般理論は既存。案 A は単一言語・正例・Gold 型。比較対象として必須 |
| A5 | 07（本人）Prop. threshold | 本文 | 像サイズ ≤ m の未知 observer の和は一つの普遍 observer に埋まり同定可能。上限なしは全正規言語を含み不可 | **案 A の問 3 の定性的部分は既に本人の原稿で閉じている** |
| A6 | Chater–Vitányi 2007, J. Math. Psych. 51(3):135–163 | abstract | 単純性原理（MDL）による理想学習者は、計算可能な確率分布からの正例だけで学習できる | 「正例だけで学べるか」の論点で Gold と対置される。単純性と有限 observer は別のバイアス。Ziv/Lan ら（arXiv:2308.03228 の反論）が述べるとおり、提示の空間を制限した結果 |
| A7 | Graf 2022, Subregular linguistics, Theoretical Linguistics 48(3–4) | abstract（応答論文） | 統語の多くの依存は木上の TSL。下位正規仮説の統語への拡張 | 言語学側の「有限の局所情報で十分」という主張の現行版。案 A が言語学に貢献するなら、ここと接続・対比する必要 |

**判定**：「有限の observer があれば学習可能」「observer を未知にしても有界なら学習可能」は既知（A1, A3, A5）。案 A が新しくなり得るのは、(i) CFL で**データ量**と observer の代数・既知性の関係を**学習器に依存しない下界**で与えること、(ii) `RS ∩ CFL` の特徴付け（TCS #1 の open problem）。

## 案 B（生成能力と学習可能性）に最も近い先行研究

| # | 文献 | 範囲 | 実際の結果 | 案 B との差 |
|---|---|---|---|---|
| B1 | Yoshinaka 2011（多次元代入可能性、MCFL の効率的学習） | 書誌のみ（Clark–Yoshinaka 2014 等で言及） | MCFL の多次元代入可能クラスの学習 | fan-out ごとの学習可能クラス |
| B2 | Clark–Yoshinaka 2014 / 2016（Topics in GI） | abstract | 分布学習を CFG→MCFG→PMCFG へ。表現力を上げても学習可能な部分クラスがある | 「表現力と学習可能性の両立」の定性的な例は既存 |
| B3 | Kanazawa–Yoshinaka 2021 | abstract | CFL の学習可能クラスの**階層**（文脈集合の正負の特徴付け） | 学習資源で CFL を分類する試みは既存。ただし所属質問つき |
| B4 | Lambert–Rawski–Heinz 2021 | 本文（要約経由） | 学習器の記憶構造×署名で下位正規の格子。資源（空間・時間）で階層化 | 正規以下で「表現力×学習資源」の格子は既存 |
| B5 | Heinz–Idsardi 2013, Top. Cogn. Sci. 5(1):111–131 | abstract | 音韻はすべて正規、統語はそうでない。領域ごとに別の学習機構という仮説 | 表現力の差を学習機構の差で説明する言語学的主張 |
| B6 | Esparza–Luttenberger–Schlund 2014, A brief history of Strahler numbers, LATA, pp.1–13 | abstract＋講演資料 | CNF の導出木の index は Strahler 数＋1（Ginsburg–Spanier の index との対応）。次元と Newton 法 | 本人の R15（Strahler 次元で多項式次数が決まる）の数学的背景。学習データへの適用は見つからなかった（**未調査の可能性あり**） |
| B7 | 本人 02-v4 研究台帳 R1–R15・RV1 | 本文（README） | fan-out 2 の失敗ルートと部分結果 | 案 B はここを再提案してはならない |

**判定**：「表現力と学習資源の階層」は正規以下（B4）と所属質問つき CFL（B3）で既に研究されている。正例・固定 observer・特徴データ長での階層は本人の系列以外に見当たらない（検索範囲では）。ただし本人の系列の中でも、異なる資源の境界が一つの不変量に還元されるという主張は、後述（06, B 節）のとおり擬多様体の水準で成り立たない。

## 案 C（人間と LLM の比較）に最も近い先行研究

| # | 文献 | 範囲 | 実際の結果 | 案 C との差 |
|---|---|---|---|---|
| C1 | Kleinberg–Mullainathan 2024, Language generation in the limit, NeurIPS（arXiv:2404.06757） | abstract | 可算個の候補言語のどの族でも**極限での生成**は可能。同定とは本質的に異なる | Gold→LLM の橋渡しの現行の中心。**同定可能なクラスでは生成は自明**（06, C 節）なので、C_s について新しいことは言えない |
| C2 | Kalavasis–Mehrotra–Velegkas 2024（arXiv:2411.09642）、Charikar–Pabbaraju 2024（arXiv:2411.15364） | abstract | 幅（breadth）付き生成の不可能性、一様／非一様生成 | 競争の激しい新領域。参入には独自の確率モデルが要る |
| C3 | Strobl–Merrill–Weiss–Chiang–Angluin 2024, TACL 12:543–561, doi:10.1162/tacl_a_00663 | abstract＋表 | Transformer の表現力の形式言語による分類のサーベイ（AC0/TC0/FO 等） | 表現力のみ。学習のサンプル複雑度とは別 |
| C4 | Yedetore–Linzen–Frank–McCoy 2023, ACL, pp.9370–9393, doi:10.18653/v1/2023.acl-long.521 | abstract | 子ども向け発話量の LSTM/Transformer は階層的規則でなく線形規則に一般化 | 人間と NN のデータ効率の実証比較。形式理論はない |
| C5 | Wilcox–Futrell–Levy 2023, Linguistic Inquiry, doi:10.1162/ling_a_00491；Lan–Chemla–Katzir 2024/2026, Linguistic Inquiry | abstract | LM が filler–gap と島制約を学ぶか（肯定）。その反論（寄生空所・ATB では失敗、APS を支持） | 刺激の貧困論争の実証の最前線 |
| C6 | McCoy–Griffiths 2025, Nature Communications 16, doi:10.1038/s41467-025-59957-y；Well ら（arXiv:2608.12974）のコメント | abstract | ベイズ事前分布をメタ学習で NN に蒸留。コメントは「事前分布ではなく初期化にすぎない」と批判 | 帰納バイアスの計算モデルの最前線 |
| C7 | Yang–Piantadosi 2022, PNAS, doi:10.1073/pnas.2021865119；Kodner–Caplan–Yang 2022 の反論 | abstract | 全計算空間上のプログラム帰納で 74 の形式言語を正例から学習 | 「強い言語特異的バイアスなしで学べる」主張とその評価法への批判 |
| C8 | Kallini ら 2024, Mission: Impossible Language Models, ACL, doi:10.18653/v1/2024.acl-long.787 | abstract | GPT-2 は不可能言語の学習に苦労する | LLM の帰納バイアスの実証 |
| C9 | 08（本人） | 本文（一部） | 固定 h で接続関係の VC_2 ≤ t_h。PACₙ の一般十分性は係争中として隔離 | 学習対象は「文脈と断片の接続関係」で、文の分布や次トークン予測ではない |

**判定**：案 C は、理論（C1–C3）も実証（C4–C8）も活発で、独立研究者が新規性を確保するのが最も難しい。既存の本人の結果（08）との接続も薄い。

## 言語学側の参照（4.5 の検討用）

| 文献 | 範囲 | 使い方 |
|---|---|---|
| Clark 2017, Computational learning of syntax, Annu. Rev. Linguist. 3:107–123, doi:10.1146/annurev-linguistics-011516-034008 | abstract | 分布学習が統語理論に何を言えるかの概観 |
| Tanaka-Ishii–Tanaka 2023, Strahler number of natural language sentences…, J. Stat. Mech.（doi:10.1088/1742-5468/ad0222, arXiv:2307.02697） | abstract | 文の Strahler 数はほぼ 3〜4。ただし**文長に対して対数的に増え、ランダム木と差がない**（自然言語固有ではない） |
| Ganardi–Lohrey, On the complexity of computing Strahler numbers（STACS 2026, arXiv:2512.19060） | abstract | 導出木の Strahler 数と index の対応、計算量 |
| Chomsky 1957（if–then／either–or の入れ子） | 書誌のみ | 06 A 節の「if–then 再帰は RS の外」の言語学的対応物 |

## 未取得・未調査（結論を覆し得るもの）

- 有限 index（derivation-bounded）CFL の学習可能性・特徴標本の文献（Ginsburg–Spanier 1968 以降）。未調査。
- 正例のみの teaching dimension／recursive teaching dimension（Zilles ら）の言語クラスへの適用。未調査。案 A の tell-tale コストの議論と重なる可能性がある。
- Wurm の tuple SCL、Clark の SCL の原論文：03 の引用経由のみ。
- Coste ら 2004（typing bias）：TCS #1 の引用経由のみ。
- 「CFG の Clark–Eyraud 代入可能性は決定可能か」に関する文献：見つけられなかった。`RS ∩ CFL` の決定可能性の議論に必要。
