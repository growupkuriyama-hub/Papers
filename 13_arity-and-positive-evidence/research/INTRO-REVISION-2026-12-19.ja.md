# タイトル・要旨・序論の改稿（2026-12-19）

- 出発点：TCS #1 の Reviewer 1・2 の目で行った模擬査読「論文13のタイトル・要旨・導入」（claude.ai プロジェクト TCS の `claude/review_paper13_title_abstract_intro_tcs1_lens_2026-12-19.md`、基準版 `3e6550f`）。
- 範囲：タイトル、要旨、§1（序論）と、§2.3 の定理2.6 直後の注一文。英日両版。
- **数学の主張と番号つきの文は変えていない。** ラベル・文献・独立数式の英日一致は `checks/replay.py` で確認した。Lean の対応表（`formalization/COVERAGE_DEC19.md`）が扱う番号つきの文には触れていない。

## タイトル

| | 旧 | 新 |
|---|---|---|
| 英 | The Arity of Substitution and the Size of Positive Evidence | Typings, Holes and the Length of Positive Evidence |
| 日 | 代入の穴数と正例証拠の大きさ | 型付け・穴の数と正例証拠の長さ |

理由：
- MCFG の文献では arity が fan-out やランクの意味で使われることがあり、「決めるのは fan-out ではなく穴の数」という本稿の主張と紛れる。本文は arity をほとんど使わない。
- size は cardinality・cost・time のどれか分からない。分類が扱うのは cost（総長）である。
- 本文の言うとおり分類の実質は一穴側（どの型付けが多項式か）にあるので、型付けを先に出した。
- ディレクトリ名 `13_arity-and-positive-evidence/` とブランチ名は変えていない。`.github/workflows/publish-13-pdfs.yml` の `name:` 行には旧タイトルが残る（表示名だけで動作に影響しない）。

## 要旨

順序を「設定 → 学習の答え（$\holes\ge2$ は常に多項式、$\holes=1$ は $\mathrm F_s$、全割り当てでは局所群）→ 下界 → 独立な検査への拡張」に組み替えた。旧要旨にはなかった $\mathrm F_s$ の形と局所群を入れた。「products of two blocks」の曖昧さ、「thickness」を rule thickness と明示しない点、「already for context-free grammars」、「every successful operator」を解消した。識別可能性は「Yoshinaka's many-sorted framework (2015) による」と書いた。

## 序論の変更

| 箇所 | 変更 | 査読の項目 |
|---|---|---|
| 冒頭文 | 定理2.6 の形（過渡冪等元の型の語が可換）で書き、局所群は全割り当ての言い換えとして添えた | R1-M5 |
| §1.1 | Gold・Angluin の背景を一段落に圧縮。CE の定義を「Yoshinaka の 0,0 として精密化された形で」と書き直した。スイスドイツ語の脚注を半分に | R1-M6, Minor（R1.11） |
| §1.2 | 「equivalently」を「one may view」に。数の一致の二穴の例を削除（一穴の型付けで足りる例だったため）。$L^*$ の例に「under the trivial typing」を加え、任意の型付けでは定理2.6(c) から従うと明記。識別可能性の出典を命題7.2 に。$\tau\le T\le|G|(1+\tau)$ で分類が尺度によらないことを明記 | R2-M3, Minor |
| §1.3 | $s_1$ の例の一つ目の理由（英語版で「longest marker word」が marked word と紛れる箇所）を削除。日本語版はもともと「目印だけの最長の語」で正しかった | R1-M4 |
| §1.4 | 題を「Commuting fibres set the price, and a second hole removes it」に。transient と fibre を冒頭で定義。鳩の巣の彩色を「語 $z$ の中で前後の部分の型」と明確化。fan-out についての主張を定理の範囲（$\holes$ を固定すると $f\le\holes$ によらない）に限定 | R1-M3, R1-M6, R2-M4 |
| §1.5 | 「realized」を「産出の一つがもつ型ベクトル」に言い換え。独立な検査の学習上の意味を一文 | R1-M3, R2-M5 |
| §1.6 | 主結果の前に四つの尺度とコストを一段落で説明。主結果A に「クラス上で成功する」。主結果B の三ブロックの言い方と判定時間を系2.10 に合わせた。主結果C の「every Boolean test」を系3.7 の主張に合わせた | R1-M3, R1-M2 |
| 先行研究 | de la Higuera (1997) の否定的結果との違いを一段落。型付けが $k,l$ の窓と同じくクラス全体で固定されたパラメータであること、定理2.6 がどの型付けがその役割を果たせるかを述べること（TCS #1 の R2.1 への答え） | R2-M5, Minor |
| §2.3 定理2.6 の後 | 「so they remain hard for every fan-out bound」を削除（定理の範囲では $\holes=1$ なら $f=1$） | R2-M4 |

## 見送ったもの

- CY16 の引用頁（「author manuscript, p. 22」）：出版版の頁を確かめられなかったので、原稿版の頁のまま残した。
- BPR の版：同じ理由で変更していない（§2.4、序論の外）。
- 序論の長さ：約 2,970 語から約 3,080 語に増えた。§1.1 の圧縮（約 −200 語）より、定義・主結果前の説明・先行研究の追加が多かった。短くするなら、次は §1.4 の二穴の段落（CY16 の引用以降）を圧縮する。

## 検査

- 英版 pdfLaTeX、日版 XeLaTeX ともビルド成功。英33頁、日32頁。
- `checks/` の7つの検査はすべて記録と一致。ただし `replay.txt` の `label` は 74 → 75 に更新した。これは今回の改稿の前から main で 75 になっていた（PR #854–#860 のどこかで記録値の更新が漏れていた）ため。

## 追補（2026-12-20）

- 序論の冒頭段落（英「We characterize exactly when …」、日「本論文は、型付き分布学習に …」）を削除した。要旨の中ほどの文とほぼ同文で、§1.4 冒頭と主結果A でも同じ答えを述べていたため（要旨と合わせて四回）。§1 は §1.1 から始まる。
- 日本語版 §1.4 の「半束だけでなく」を「半群だけでなく」に直した（英語版の「not only on the semigroup」に合わせる。`f5132d1` で入ったずれ）。
- 両版ビルド成功、`checks/` の7つの検査はすべて記録と一致。
- 序論「証明の考え方」の第一文を書き換えた。旧版は同じ関係を「交換可能」「同値（inequivalent）」と二通りに呼び、定義前の \(\equiv_{L,s}\) に頼っていた。補題（One context, one class）の「同じ型の」という条件も落ちていた。新版は「同じ分布をもつ（どの文脈も両方を受理するか、どちらも受理しない）」に揃え、「同じ型で長さの異なる組」と条件を明記した（英日）。
