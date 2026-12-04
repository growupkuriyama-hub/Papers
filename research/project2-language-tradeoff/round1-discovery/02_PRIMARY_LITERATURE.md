# 02 — 一次文献監査（検索日 2026-12-05）

凡例: READ FULL / READ RELEVANT SECTIONS / ABSTRACT ONLY / UNAVAILABLE。読めた範囲だけを書く。逐語引用はしない。

| # | 文献 | 状況 | 観測・仮定・結論（読めた範囲） | 今回との重複・違い |
|---|---|---|---|---|
| 1 | Koplenig, Meyer, Wolfer & Müller-Spitzer 2017, PLoS ONE 12(3):e0173614, doi:10.1371/journal.pone.0173614 | ABSTRACT ONLY（+本文冒頭の抜粋） | 約 1,200 言語・1,500 超の聖書翻訳で、語順の情報量と語構造の情報量の間に負の統計的関係。Zipf の最小努力原理による解釈 | 相関研究。因果・機構の主張なし。今回の対象（符号器・復号器の制約）とは別 |
| 1b | CLREL 2025（ACL Anthology 2025.clrel-1.9）Koplenig 2017 の再検討 | ABSTRACT ONLY | 語境界の操作だけで同様のトレードオフが再現でき、形態と統語の交換の証拠とは見なせないと主張 | 相関の解釈への批判。**「総量一定」型の主張への警告** |
| 2 | Sinnemäki 2008, *Complexity trade-offs in core argument marking*, in Miestamo et al. (eds.), Language Complexity (SLCS 94) | ABSTRACT ONLY | 50 言語標本で、語順の機能的使用と形態標示（特に従属部標示）の有無に統計的に有意な逆依存 | 類型論的相関。Sinnemäki の他の研究ではトレードオフは多くが否定的という整理（2014 スライド） |
| 3 | Levshina 2021, Frontiers in Psychology 12:648200（trade-off から因果ネットワークへ） | ABSTRACT ONLY | 集計変数どうしの相関ではなく、用法の手がかりの因果ネットワークで見るべきと主張 | 方法論上の注意（集計変数の問題） |
| 4 | Berdicevskis & Piperski 2020, *Corpus evidence for word order freezing in Russian and German*, UDW 2020 pp. 26–33 | ABSTRACT ONLY | UD treebank で、格の共形などで項が形態的に区別できない節は S・V・O の順序がより固定的。両言語で有意 | **今回考えていた「共形 ⇒ 語順固定」の UD 検定は既知**。12 ではこれと異なる予測（一致の時点）を検定する |
| 5 | Bader & Meng 1999（J. Psycholinguistic Research 28）; Bornkessel, Schlesewsky & Friederici 2002; Bader, Häussler & Bayer（頻度と構造） | ABSTRACT ONLY | ドイツ語の主語・目的語曖昧性の処理、目的語先行の処理負荷、"den" の曖昧性の頻度 | 12 の検定設計の背景（一致による曖昧性解消のタイミング） |
| 6 | Witsenhausen 1976, *The zero-error side information problem and chromatic numbers*, IEEE Trans. IT 22(5):592–593 | ABSTRACT ONLY | 送り手も側情報を知るなら自明、知らないなら零誤りの最小アルファベットは特性グラフの彩色数 | **大域的な零誤り標示の基準そのもの** [KNOWN] |
| 7 | Alon & Orlitsky; Koulgi, Tuncel & Rose 2003（IEEE Trans. IT 49(1)）; Körner（グラフエントロピー） | ABSTRACT ONLY | 可変長・漸近の零誤り側情報符号化、complementary graph entropy | 漸近率の既知の枠組み |
| 8 | Gurevich & Shelah（無限二分木の MSO 一様化の否定）; Lifsches & Shelah 1996/1998（J. Symbolic Logic 61, 63）; Carayol & Löding 2007 | ABSTRACT ONLY | 無限二分木では MSO 定義可能な選択関数がない。定義可能な整列順序をもつ木では選択関数が定義可能 | 有限の順序木では文書順が MSO 定義可能なので一様化が成り立つ — 05 の Thm A1 で使う（自分で証明、既知の系と判断） |
| 9 | Nordlinger 1998, *Constructive Case* (CSLI); Sadler & Nordlinger 2006, Linguistics 44(3):459–487, doi:10.1515/ling.2006.016; Butt の書評 | ABSTRACT ONLY（+講義スライド） | 非配置型オーストラリア諸語で、格の豊富さと語順自由・不連続構成素を結びつける。格の積み重ね（Kayardild, Martuthunira）、節レベル情報の格標示（modal / complementizing case） | 05 の「積み重ね = 経路準同型標示」の言語学的対応物 |
| 10 | Aissen 2003（DOM）; Malchukov 2008（大域的な格分裂） | 本ラウンドでは未検索 → UNAVAILABLE | — | 09 で既知の機能的説明として扱い、新規性を主張しない |
| 11 | Futrell, Hahn, Gibson ら（効率的通信、依存距離） | 本ラウンドでは個別に未読（Round 1 の語順研究で一部要約のみ） | — | 依存距離は 12 の競合要因として言及のみ |
| 12 | Grambank / WALS / AUTOTYP | 未取得 | DOM・格の積み重ねの変数とライセンスは未確認 | 12 で必要データとして記録 |
| 13 | UD German-HDT（CC BY-SA 4.0）, UD German-GSD（CC BY-SA 4.0） | データ本体（前作業で取得済みの clone、HEAD 8c45e44 / f223fbc） | — | 12 の検定データ |

## 新規性の危険（最初に判明したもの）
- 大域的零誤り標示 = 彩色数（Witsenhausen）。
- 弱い保証（語順選択）= マッチング（Hall）。
- 共形 ⇒ 語順固定（Berdicevskis & Piperski 2020）。
- 格の豊富さ ⇔ 語順自由・不連続（Nordlinger）。
これらを新規成果として数えない。
