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
