# 13 文献（最小安全観測に関わるもの）

範囲：**本文**／**abstract・抜粋**／**書誌のみ**。

| 文献 | URL / DOI | 範囲 | 使った事実・定理 | 本研究との関係 |
|---|---|---|---|---|
| Alur–Kumar–Madhusudan–Viswanathan 2005, *Congruences for visibly pushdown languages*, ICALP 2005, LNCS 3580:1102–1114 | doi:10.1007/11523468_89；著者版 https://www.cis.upenn.edu/~alur/Icalp05.pdf | abstract | 任意の言語 `L` に、統語合同に似た語の合同を定義し、それが有限指数 ⇔ `L` が VPL。最小決定性 VPA の研究 | **VPL を特徴付ける合同（認識側）**で、衝突対を結ばないという「安全性」の概念はない。15 R1–R4・14 O2–O4 と同値な主張は abstract からは見当たらない。本文の精読は未了 |
| Meakin–Sapir 1993, *Congruences on free monoids and submonoids of polycyclic monoids*, J. Austral. Math. Soc. A 54:236–253 | doi:10.1017/S1446788700037149 | abstract と冒頭 2 頁 | 自由モノイド `X*` の合同と、多巡回モノイド `P(X)` の「正自己共役な逆部分モノイド」の一対一対応。`P(X)` は制限 Dyck 言語の統語モノイド | 安全性（衝突の回避）を扱っていない。この対応で `Safe(D_k)` を記述できる可能性があり、**次回の道具候補** |
| Mesyan–Mitchell–Morayne–Péresse, *The structure of a graph inverse semigroup*, arXiv:1409.4380 | https://arxiv.org/pdf/1409.4380 | 抜粋 | Cor. 12：多巡回モノイド `P_n` が合同自由 ⇔ `n > 1` | 15 R2・R4 で使用 [KNOWN] |
| Clifford–Preston（双巡回半群） | Wikipedia「Bicyclic semigroup」、Cambridge の論文抜粋（*inverse semigroups all of whose proper homomorphic images are groups*） | 二次資料 | `B` の真の準同型像は巡回群。最小の群合同 `σ` は `a−b = c−d` | 15 R4 で使用 [KNOWN]。原典は未読 |
| 07（本人）Thm reconstruction monotonicity | `07_Minimal_Observation_Is_Not_Enough/main.tex` 本文 | 本文 | 比較可能な有限 observer `h ⪯ g`（`g` が細かい）で `L(B_g(K)) ⊆ L(B_h(K))`、特徴標本の包含 | 18 L1 は**比較不能な**安全な observer についての支配（統語射がすべてを支配）で、07 の拡張。証明の鍵は 14 O3 |
| Book–Otto, *String-Rewriting Systems*（完備書換え系と Thue 合同） | 書誌のみ | — | 停止し合流的な書換え系では、生成される合同は正規形の一致 | 15 R3・R4 (c) で使用 [KNOWN] |
| Yoshinaka 2015（MoL） | ACL W15-2308 | 前回の要約のみ | sort の扱い | **今回も本文未読**。E1 の定性的部分の新規性は引き続き主張しない |
| Collins–Köcher–Zetzsche, MFCS 2025 | doi:10.4230/LIPIcs.MFCS.2025.38 | abstract | 半線形集合の認識可能分離は coNP 完全 | 有界言語ルート（16 §3）は今回着手せず |

## 判定

- 「安全合同の順序（最大・極大）」「共起への痕跡」「統語剛性」「回文の非剛性」「`Rec` の支配定理」は、検索範囲の文献に同じ主張が見当たらない。ただし Alur ら 2005 と Meakin–Sapir 1993 の本文は未精読で、**新規性は暫定**。
- 一方、使った代数の事実（`P_n` の合同自由性、`B` の像、完備書換え）はすべて既知で、結果の深さはそれらの組み合わせの範囲にある。
