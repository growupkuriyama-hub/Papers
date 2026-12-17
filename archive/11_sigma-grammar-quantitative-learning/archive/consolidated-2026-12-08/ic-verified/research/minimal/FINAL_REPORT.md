# 論文11：自己完結・短縮版の最終記録

**判定：READY FOR AUTHOR REVIEW（著者確認用。投稿可の判定ではない）**

## 1. 正本と旧版

- 現在の正本：[TeX](../../main.tex)・[PDF](../../main.pdf)、参考文献込み **13ページ**。余白・文字サイズ・文書クラスは旧版のまま。主要な証明を本文に残し、ページ数の目標に合わせた水増しは行わなかった。
- [旧版](../../archive/pre-minimal-2026-12-07-597e3f9/)、**26ページ**。旧TeX・PDFと当時の直下全ファイル7本をGit blob一致で確認。現行を退避して別ブランチに復元する手順は[こちら](../../archive/README.md)。旧TeXは別作業場所で元のバイト列に復元し、26ページに再ビルドできることも確認した。
- 正本TeX blob: `e675e0a071227f0a039b94ba7a135177a699d82e`、PDF blob: `454c2e5e5241e45f8f54e16e881a2423fb2c9208`。

## 2. 残した主要結果

| 現行番号 | 旧ラベル | 内容 |
| --- | --- | --- |
| 2.1 | `thm:shorten` | 加法的サイズの短縮。正サイズ基底・任意の代替・ゼロコストを明示。 |
| 3.5 | `thm:charsample` | 生成可能な分布代表による特徴データの総サイズ上界。 |
| 4.1 | `prop:lift-minimal` | canonical liftの最小性。 |
| 4.2 | `prop:pair-graph` | mergeable pairの閉路と非LGの同値性、明示演算表の判定。 |
| 4.3–4.4 | `lem:lift-path`, `thm:dichotomy` | 全行に同じ切替を適用する経路補題と全有限観測子の型付き厚さ分類。下界は単項・規則ランク2。 |
| 5.1 | `thm:comb-evidence` | 同一2状態観測子のRTG対monadic simple CFTG。特徴標本・semantic locking・通常の部分木DAGの下界。 |
| 6.1–6.2 | `prop:compressed-evidence`, `cor:explicit-output` | 直線プログラムによる多項式記述と、明示SUB・RTGの出力下界。 |

## 3. 退避

[旧ラベル・節・原文範囲・検証状況・依存先の一覧](../../archive/OMITTED_INDEX.md)。削除箇所を含む原文全文の14分割について、旧TeXの指定行のバイト列とリモートblobのSHAを照合した。既存の研究・監査・実験記録は削除していない。特に02-v3の孤立文字結果を使う比較は原文・依存先付きで退避し、現行版では結論しない。

## 4. 依存・証明・ビルド監査

- [定理依存監査](DEPENDENCY_AUDIT.md)：未出版自著への証明上の依存は0。先行アイデアの帰属は残した。本文・参考文献にローカルのTeX入力はない。
- [敵対的な証明点検](PROOF_AUDIT.md)：側枝、線形非削除、零コスト、窓の積と全行切替、対グラフ、全ソートのcomb・空因子、特徴標本とlockingの量化、SLPのビット長を再点検。有限回帰実験は一般証明と区別。外部・著者の査読とは異なる。
- [原典監査](SOURCE_AUDIT.md)：Yoshinaka (2015)、Fernau (2007)、Clarkらの著者公開版を確認。Kasprzik–Yoshinaka (2011) は出版社の要旨と書誌のみ。全文未照合で、未確認の優先権は主張しない。
- ローカルでlatexmkを完走。未解決参照・引用、欠落文字、overfull、警告なし。全13ページのレンダリングを目視点検。GitHub CIによる論文11の検証は実施していない。
- 著者自身による数学・引用・自己重複の最終確認とAI利用開示の承認は未了。[ElsevierのAI方針](https://www.elsevier.com/about/policies-and-standards/generative-ai-policies-for-journals)に照らし、現行の研究用開示を著者が確認してから投稿稿に確定する。投稿手続き・arXiv更新・外部連絡は行っていない。

## 5. 検証済みリモートSHA

- 旧版main: `597e3f9a97987bc53d165aa4798d8dda08284456`
- アーカイブ先行統合: [#230](https://github.com/growupkuriyama-hub/Papers/pull/230) / [#231](https://github.com/growupkuriyama-hub/Papers/pull/231)
- 正本を含む作業ブランチコミット: `b64d2a6bcaba9c14ad0100e1339b97a3595780b6`
- 正本のmain統合コミット: `97bcf7fc3c330b7080951fdffeabd7586fb4a66e` ([#232](https://github.com/growupkuriyama-hub/Papers/pull/232))。正本・旧版をリモートから再照合済み。最終報告だけを追加する後続コミットは、この正本のSHAを変えない。

## 6. 正本統合までの全ファイル差分

次の一覧は旧版mainから正本統合コミットまで。後続の報告コミットはこの `FINAL_REPORT.md` だけを追加する。論文11以外に差分はない。

| パス | 変更 |
| --- | --- |
| `PAPER.yaml` | modified |
| `PROGRESS.md` | modified |
| `README.md` | modified |
| `archive/OMITTED_INDEX.md` | added |
| `archive/README.md` | added |
| `archive/omitted/auxiliary-algebra.tex` | added |
| `archive/omitted/bibliography.tex` | added |
| `archive/omitted/cfg-mcfg.tex` | added |
| `archive/omitted/layers.tex` | added |
| `archive/omitted/learning-supplement.tex` | added |
| `archive/omitted/limits-and-superseded-back-matter.tex` | added |
| `archive/omitted/observer-supplement.tex` | added |
| `archive/omitted/original-comb-and-sharing.tex` | added |
| `archive/omitted/original-learner.tex` | added |
| `archive/omitted/original-lift.tex` | added |
| `archive/omitted/original-model-learning-and-lift.tex` | added |
| `archive/omitted/signature-and-auxiliary-shortening.tex` | added |
| `archive/omitted/superseded-front-matter.tex` | added |
| `archive/omitted/unary-short-data.tex` | added |
| `archive/pre-minimal-2026-12-07-597e3f9/.gitignore` | added |
| `archive/pre-minimal-2026-12-07-597e3f9/PAPER.yaml` | added |
| `archive/pre-minimal-2026-12-07-597e3f9/PROGRESS.md` | added |
| `archive/pre-minimal-2026-12-07-597e3f9/README.md` | added |
| `archive/pre-minimal-2026-12-07-597e3f9/RESEARCH_PLAN.md` | added |
| `archive/pre-minimal-2026-12-07-597e3f9/main.pdf` | added |
| `archive/pre-minimal-2026-12-07-597e3f9/main.tex` | added |
| `main.pdf` | modified |
| `main.tex` | modified |
| `research/minimal/DEPENDENCY_AUDIT.md` | added |
| `research/minimal/PROOF_AUDIT.md` | added |
| `research/minimal/REPORT.md` | added |
| `research/minimal/SOURCE_AUDIT.md` | added |
| `research/minimal/parser_profiles.log` | added |
| `research/minimal/parser_profiles.py` | added |
