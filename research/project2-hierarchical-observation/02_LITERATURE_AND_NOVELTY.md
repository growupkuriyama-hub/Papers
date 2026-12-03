# 02 先行研究と新規性（2026-12-04）

読めた範囲：**本文**／**abstract**（＋検索結果の抜粋）／**書誌のみ**。見つからなかったことは新規性の証明ではない。

## 1. 構造つきデータからの学習（H3 に対応）

| 文献 | 書誌・URL | 範囲 | 関連する結果 | 本研究との差 |
|---|---|---|---|---|
| Sakakibara 1992 | Efficient learning of context-free grammars from positive structural examples, Inf. Comput. 97:23–60, doi:10.1016/0890-5401(92)90003-x | abstract | 正の構造例（ラベルなし導出木＝骨格）から可逆 CFG を学習。骨格が得られれば全 CFL を効率よく学べる | **完全な構造（骨格）を与えれば CFL は学べる、は既知**。本研究は文字単位の極性だけを使い、文字列だけを入力とする |
| Sakakibara 1990 | Learning context-free grammars from structural data in polynomial time, TCS 76(2–3):223–242 | 書誌のみ | 構造データからの多項式時間学習 | 同上 |
| Seki–Kobayashi 2004 | Efficient learning of k-reversible CFGs from positive structural examples, ICGI 2004, doi:10.1007/978-3-540-30195-0_30 | abstract | k-可逆 CFG を正の構造例から学習 | 同上 |
| Kasprzik–Yoshinaka 2011 | Distributional learning of simple context-free tree grammars, ALT 2011, doi:10.1007/978-3-642-24412-4_31 | abstract | 文字列の分布学習の技法を単純 CFTG にそのまま移せる | 木上の分布学習の移送は既知。H3 を旗艦にしない理由 |
| López–Sempere–García 2004 | Inference of reversible tree languages, IEEE Trans. SMC-B 34(4):1658–1665 | 書誌のみ（上記の参考文献欄） | 木言語の正例学習 | 同上 |

## 2. 可視プッシュダウン言語（H1・H4 に対応）

| 文献 | 書誌・URL | 範囲 | 関連する結果 | 本研究との差 |
|---|---|---|---|---|
| Alur–Madhusudan 2004 / 2009 | Visibly pushdown languages, STOC 2004, doi:10.1145/1007352.1007390；Adding nesting structure to words, JACM 56(3), 2009, doi:10.1145/1516512.1516518 | abstract | 入力文字を call/return/internal に分割。VPL は正規言語の良い性質を持ち、正規木言語と対応 | 本研究の `ν` は VPL の分割と同じもの。**分割が与えられれば構造が見える、という発想自体は既知** |
| Alur–Kumar–Madhusudan–Viswanathan 2005 | Congruences for visibly pushdown languages, ICALP 2005 | 書誌のみ | VPL の合同と最小化 | 04 N1 の「安全な合同」と関係する可能性。**未確認で、最優先の確認対象** |
| Muškardin–Burgstaller 2025 | Passive model learning of visibly deterministic context-free grammars（PAPNI）, arXiv:2508.16305 | abstract | 分割を既知として、正例と負例から可視決定的 CFG を受動学習（RPNI の一般化） | 負例を使う。本研究は正例のみで、分割に見えない CF 構造（`L_m` の `x^n…y^n`）も同時に扱う |
| Jia–Tan 2024 | V-Star: Learning visibly pushdown grammars from program inputs, arXiv:2404.04201 | abstract | 所属質問つきの能動学習（L* の拡張）で VPG を学ぶ | 問い合わせを使う |
| Berstel–Boasson 2002 | Balanced grammars and their languages | 書誌のみ（Alur–Madhusudan の言及） | 釣り合い言語 | 比較対象 |

## 3. 分布学習の一般枠組み

| 文献 | 範囲 | 関連 | 判定 |
|---|---|---|---|
| Yoshinaka 2015, General perspective on distributionally learnable classes, MoL 14, ACL W15-2308 | 前回の要約 | sort つき署名の一般枠組み。Thm 1：代入可能な Σ-言語の正例からの同定 | **05 E1 の定性的部分は、無限個の sort を許すこの枠組みの特殊化である可能性が高い**。sort の集合が無限でよいか、仮定 3 との整合を本文で確認する必要がある（未精読） |
| Clark–Eyraud 2007；Clark 2010（SCL）；Kanazawa–Yoshinaka 2021・2023 | 前回 | 有限型・所属質問つきの分布学習 | 本研究の起点 |

## 4. 代数（双巡回・多巡回モノイド）

| 文献 | 範囲 | 関連する既知事実 |
|---|---|---|
| Clifford–Preston（双巡回半群）；Wikipedia「Bicyclic semigroup」 | 検索結果の要約のみ | `B` は `D_1` の統語モノイド。`B` の準同型像は巡回半群か `B` 自身 [KNOWN] |
| Nivat–Perrot（多巡回モノイド）；Meakin–Sapir 1993, Congruences on free monoids and submonoids of polycyclic monoids, J. Austral. Math. Soc. A 54:236–253, doi:10.1017/S1446788700037149 | abstract と冒頭 | 多巡回モノイドは制限 Dyck 言語の統語モノイド。自由モノイドの合同と多巡回モノイドの「正自己共役な逆部分モノイド」の一対一対応 |

**判定**：04 N1（`D_1` に安全な合同はすべて統語合同に含まれる）は、「安全（衝突対を結ばない）」という分布学習固有の条件についての主張で、上の既知事実の言い換えではない。ただし Meakin–Sapir の対応や Alur ら 2005 の合同論の中に同値な主張がある可能性は残る（**未確認**）。

## 5. 数理言語学

前回の一覧（Graf 2022 の下位正規統語、Heinz–Idsardi 2013、Clark 2017、Yedetore ら 2023、Lan–Chemla–Katzir、Tanaka-Ishii–Tanaka 2023）を引き継ぐ。Chomsky (1957) の if–then／either–or、Crespi-Reghizzi の演算子順位文法の推論・McNaughton の括弧言語（構造つき入力の古典）は書誌のみ。

## 6. D 案の補助ルート

| 文献 | 範囲 | 関連 |
|---|---|---|
| Collins–Köcher–Zetzsche, The complexity of separability for semilinear sets and Parikh automata, MFCS 2025, LIPIcs 345:38, doi:10.4230/LIPIcs.MFCS.2025.38（arXiv:2410.00548） | abstract | 半線形集合の認識可能分離は coNP 完全。Choffrut–Grigorieff の決定可能性に基づく。**衝突関係と対角関係の認識可能分離として P1（前回）を扱うルートの道具になり得る。今回は未着手** |

## 7. 総合判定

- **H3（完全な構造データ）は既知**（Sakakibara、木言語の分布学習の移送）。旗艦にしない。
- **H1（可視性の分割）も、分割を既知とする学習は既存**（PAPNI は正例＋負例、V-Star は所属質問）。正例のみ・分布学習・可視でない CF 構造との混合（05 P3、E1.1）は、検索範囲では見当たらない。ただし定性的な学習可能性は Yoshinaka 2015 に含まれる可能性が高い。
- 今回の結果のうち新規性の候補は、**04 N1（剛性）、N2、N3（極性の必要十分性）、05 P1（括弧の種類は不要）、P3（混合）、P4 と N1 の対比（数える型と入れ子型）**。いずれも「代入の安全性」という概念に固有で、VPL 理論の言い換えではないと考えるが、Alur ら 2005 と Meakin–Sapir 1993 の本文確認が済むまでは**新規性は暫定**。
