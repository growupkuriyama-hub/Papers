# Project #2 RS の言語学的意義 Round 1 — 統合版
判定：**NO-GO（言語学的旗艦として凍結）**、(i) 40 / (ii) 52 / (iii) 20。最終判定は 14、再開条件は 15。
branch（local のみ、push 不可）：`project2/rs-linguistic-significance-research`、base `origin/main` = `04b687c40cabd6afaed7520426af65a8aa0ff37d`。
## 目次
- 00_PROGRESS.md
- 01_ASSET_AUDIT.md
- 02_FORMAL_SCOPE.md
- 03_LITERATURE_AND_LINGUISTIC_TARGET.md
- 04_CONSTRUCTION_ATLAS.md
- 05_SEPARATION_THEOREMS.md
- 06_REPRESENTATION_AND_TRANSFER.md
- 07_FEATURES_AND_LEARNING.md
- 08_CHARACTERIZATION_TARGETS.md
- 09_PREREG.md
- 10_EXPERIMENT_RESULTS.md
- 11_EMPIRICAL_PREDICTIONS.md
- 12_ADVERSARIAL_AUDIT.md
- 13_CANDIDATE_COMPARISON.md
- 14_FINAL_VERDICT.md
- 15_NEXT_PROMPT_OR_FREEZE.md
- code/README.md


---

<!-- source: 00_PROGRESS.md -->

# 00 進捗記録 — Project #2 RS の言語学的意義 Round 1

開始：2026-12-05（JST）。担当：Claude（Opus 5.5）。依頼文：`claude_rs_linguistic_significance_round1.md`（ユーザー添付）。

## 開始点の実測

| 項目 | 値 | 方法 |
|---|---|---|
| remote | `https://github.com/growupkuriyama-hub/papers`（公開、匿名読み取り） | `git ls-remote` |
| `origin/main` | `04b687c40cabd6afaed7520426af65a8aa0ff37d`（過去記録と一致。実測） | `git ls-remote`、2026-12-05 15:1x JST |
| 新規 branch `project2/rs-linguistic-significance-research` | remote に**存在しなかった**ので main から新規作成（local） | `git ls-remote` |
| 読み取り専用で参照した branch | `project2/claude-strategy-review` = `f161d5f5…`、`project2/hierarchical-observation-research` = `3c2dc272…`、`project2/semantic-universals-research` = `8976555b…` | `git fetch --depth 1` |

## push の状況（重要）

- 書き込み権限付きでリポジトリを接続する操作（`add_repo access=push`）は、このセッションの権限判定で**拒否された**。依頼文 §1 に従い回避策は取らない。
- したがって **remote への push は 0 回**。全ての commit は local のみ。
- 代替：incremental bundle（base = `04b687c…`）を作成し `git bundle verify` と別 clone での復元を検証する（結果は末尾と 14_FINAL_VERDICT.md）。
- 統合版は claude.ai の Project「TCS」に保存する（保存機能が使えた場合のみ記録）。

## 段階の記録

| 段階 | 状態 | local commit | 備考 |
|---|---|---|---|
| §1 開始記録 | 完了 | このファイルの最初の commit | push 不可 |
| §2 資産監査（実物） | 完了 | 01, 02 | TCS #1 `main.tex`（main@04b687c、2670 行）の定義・Prop. finite-info-closure・§9（境界）・結論を本文で確認 |
| bounded 検証 `code/check_audit_and_pairs.py` | 完了：32 検査、失敗 0 | code/ | 出力 `check_audit_and_pairs_output.txt` |
| §3 文献 | 部分（一次資料の一部を本文確認、残りは書誌のみ） | 03 | 03 に取得状況を記録 |
| §4 構文アトラス・最小対 | 完了（人工モデルのみ） | 04, 05 | |
| §5 表現・移送 | 完了 | 06 | |
| §6 素性・学習 | 完了 | 07 | |
| §7 特徴付けの標的 | 完了（部分証明） | 08 | |
| §8 事前登録 → 合成実験 | 09 を実験前に commit、その後 10, 11 | 09, 10, 11 | 実データ・人間判断は未取得 |
| §9–12 | 完了 | 12–15, FULL | |

## 判定

NO-GO（言語学的旗艦として凍結）。(i) 40 / (ii) 52 / (iii) 20。詳細は 14、再開条件は 15。

## 次に行う一つのタスク

なし（凍結）。再開条件は 15_NEXT_PROMPT_OR_FREEZE.md。

## 保存・検証の実測（最終）

- push：**0 回**（権限が得られなかった）。remote に branch は存在しない。
- 復元テスト（1 回目、commit `36564b2` の bundle）：`git bundle verify` は okay、`origin/main` の新しい shallow clone に bundle から fetch して tree が完全一致。全コードを再実行し、**統計量（検査 32/32、生成数・過剰生成数）は一致、表示する例の語だけが Python の集合順序で変わる**ことを発見 → 例の選択を決定的にして出力を再生成（09 変更記録 2）。PYTHONHASHSEED=1,2 で出力一致を確認。
- 最終 bundle の検証・復元・再実行の結果は、ZIP 内の `VERIFICATION.txt` に記録（この文書の commit より後に作るため、ここには書けない）。


---

<!-- source: 01_ASSET_AUDIT.md -->

# 01 既存資産の監査（実物）

ラベル：`[KNOWN]` 既存原稿・文献 / `[PROVED IN THIS RUN]` / `[COUNTEREXAMPLE]` / `[UNVERIFIED]` / `[CORRECTION]` 過去記録の訂正。

## 1. 読んだもの

| 資料 | 所在・SHA | 読んだ範囲 |
|---|---|---|
| TCS #1 `01_fixed-h-cfg/main.tex` | main@`04b687c4`（最終変更 2026-12-03）、2670 行 | §2.3 fixed-typing（Def. hsubst, Lem. fresh-identity）、§3 Prop. regular-auto、Prop. finite-info-closure と証明、§6 Prop. linear-separator-example（`L_{±,e}`、4 元 typing）、§9 全体（Δ*、CTR_B、Lem. finite-monoid-obstruction、CTR、`D_1`、Lem. rs-fixed-quotient、Łukasiewicz、Prop. 9.7 Clark CONG との比較）、Conclusion（「characterizing RS∩CFL remains open」） |
| strategy review | `project2/claude-strategy-review`@`f161d5f5` `06_PROOF_ATTEMPTS.md` 全文、`08_FINAL_RECOMMENDATION.md` 全文、`code/ifthen_check.py` | A0–A5′、B1–B2、C1–C2、P1・N1 の計画 |
| hierarchical | `project2/hierarchical-observation-research`@`3c2dc272` `PROJECT2_HIERARCHICAL_RESEARCH_FULL.md` 目次・§00–03、`07_LINGUISTIC_APPLICATION.md` 全文、`05_POSITIVE_RESULTS.md` P4 と実験表 | N1–N3, P1–P4, E1, F1/F2 の主張文と証明位置 |
| safe observers | 同 branch `PROJECT2_SAFE_OBSERVERS_FULL.md`（R1–R5, O1–O4, F1–F4, 例の表） | §12–17 |
| 02-v3, 03, 07, 09 | **未読**（今回の論点に必要な命題は上記経由の引用のみ。新たに依拠していない） | — |

**Yoshinaka (2015) の特殊化であるという著者自身の記述**：`main.tex` l.68–84, 156–158 で確認 `[KNOWN]`。TCS #1 の定性的な再構成・Gold 同定は Yoshinaka 2015 Thm 1・Lem 3 の特殊化と明記され、主な新規性は特徴データの量的評価（BUNF typed thickness、指数分離）。今回、既存定理は新発見として数えない。

## 2. 定義の照合

- RS の定義は原稿 Def. hsubst（有限半群への全射 `s: Σ⁺ → S`、非空語のみ比較）と依頼文 §2.2 が一致。空語は比較しない。`[KNOWN]`
- `RS := ⋃_s RS_s` は「表現力の比較のためだけ」（原稿 §3）。`RS ∩ CFL` は Gold の意味で正例から学習不能（REG を含む）と原稿自身が述べる（l.464–468）。`[KNOWN]`
- Prop. finite-info-closure：(i) `RS_s ∩ RS_t ⊆ RS_{s×t}`、(ii) 正規フィルタ、(iii) 任意の（消去を含む）逆準同型、いずれも**型付けの変更を伴う**閉包。固定 `s` の閉包ではない。`[KNOWN]`

## 3. 過去記録の検証結果

| 項目 | 結果 | 根拠 |
|---|---|---|
| REG ⊆ RS | 正しい `[KNOWN]` | Prop. regular-auto |
| **`{aⁿbⁿ}` は自明な typing でも代入可能** | **誤り `[CORRECTION]`** | Clark–Eyraud 2007 §6.1 自身が `{aⁿbⁿ : n>0}` は代入可能でないと述べる（`a`, `aab` が `(a,bb)` を共有し `(a,abbb)` で分かれる）。今回 `code/check_audit_and_pairs.py` で四文証明書 `(a, aab, (ε,b), (ε,abb))` を確認。safe-observers F2 の「Clark–Eyraud 代入可能な言語（たとえば `{aⁿbⁿ}`）」も誤り。正しくは：`{aⁿbⁿ}` は**形の typing**（先頭文字・末尾文字・文字集合）で RS（05 定理 E1）。混同の源は TCS #1 の `L_all = {aⁿξbⁿ}`（中心記号あり）が CE 代入可能である事実と思われる |
| `D_1`, `{aⁿbᵐ : n≥m}`, CTR, Łukasiewicz が RS 外 | 正しい。`D_1`・CTR・Łukasiewicz は原稿 §9 `[KNOWN]`。`{aⁿbᵐ: n≥m}` は `{aⁱ}` が文として `(ε,ε)` を共有し `(ε,bʲ)` で分かれる無限クリーク `[PROVED IN THIS RUN]`（自明だが原稿にはない） | |
| A4（if–then） | 正しい。`x_i=(pc)^i a^i` の共有文脈 `(a^j,(pc)^j p)` は `i ≤ j` のときだけ受理（連鎖型）。二つの独立なオラクル（スタック模倣と CFG パーサ）で `i<j≤6` を確認、両オラクルは長さ ≤11 の全語で一致 | `code/` |
| A4′ の「深さ」 | **定義を確定 `[CORRECTION/明確化]`**：前回コードの深さ `d` は「条件節への埋め込み深さ」。これは「未完の if の最大数（接頭辞での #a−#c の最大値）」と、この文法では全ての語で一致する（then 以後の帰結節は if を閉じた後なので数えない）。証人語では両方ちょうど `j`（共有側）と `i`（分離側）。一方、**導出木の高さ**は証人語で `j+2` になり、木の高さで切った言語では `x_1,…,x_{k−2}` までしか使えない（`μ ≥ k−2`）。A4′ は「未完の if の数 ≤ k」で述べるのが正しい | `code/` |
| A4′ の上界 | 新規記録：`L_if^{(k)}` の統語モノイドの正部分の大きさは k=1..6 で 14, 44, 100, 190, 322, 504（概ね `Θ(k³)`）。よって `k ≤ μ(L_if^{(k)}) ≤ |Synt⁺|`。下界と上界の間（`k` vs `k³`）は未解決 `[EXPERIMENT ONLY]` | `code/` |
| **A5-R (iii) の旧証明** | **穴があった `[CORRECTION]`、修復可能 `[PROVED IN THIS RUN]`**：「共有文脈は同じ成分経由」は誤り。`ca ∈ L1` と `e ∈ L2` は `(ε,ε)` を共有する（成分をまたぐ共有）。一般に成分をまたぐ共有は `(ε,ε)` に限られ（`u≠ε` なら `u` の先頭が `c` と `e` の両方、`u=ε, v≠ε` なら `L2` の語が `a`/`b` で終わることになり不可能）、そのとき `x ∈ L1` は `c` を含み `y ∈ L2` は `e` を含むので**形が異なる**。旧証明は最初に同形の無限部分クリークに制限しているので、その段階で成分をまたぐ辺は消え、残りの議論は成立する。結論 (iii) は正しい | 05 §A5-R |
| A5-R の各成分 | `L1`, `L2` は**それぞれ RS**（形の typing）`[PROVED IN THIS RUN]`（05 定理 E1 の特別な場合）。よって A5-R は「RS は和集合で閉じない」ことの例（H_B の形式的な実例） | 05 |
| A5′ | 予想のまま `[CONJECTURE]`。N1 は未証明のまま。今回、等式成分の場合の部分結果（05 定理 U）を得た | 05, 08 |
| hierarchical の P4（A5-R は Parikh×形で安全） | 再読、正しい。ただし旧 A5-R の証明に依拠しているので、上の修復が必要 | |
| hierarchical の N1–N3, P1–P3 | 再検証していない（今回は依拠しない）`[UNVERIFIED in this run]` | |
| safe-observers R3（回文は統語剛性でない）、L2（回文で Rec は汎化しない） | 再検証していない `[UNVERIFIED in this run]`。今回は「偶数回文は RS 外」だけを独立に再確認（`a b^{2k} a` が互いに衝突、bounded） | |

## 4. 訂正表（この round で記録。先行 branch は上書きしていない）

1. `{aⁿbⁿ}` は Clark–Eyraud 代入可能**ではない**（strategy review の依頼文前提、safe-observers F2）。RS 所属は形の typing による。
2. A5-R (iii) の旧証明の成分分離の主張は誤り。同形部分族への制限で修復。
3. A4′ の深さは「未完の if の数」で定義する。木の高さの場合は下界が `k−2` に下がる。
4. 「深さ k で μ ≥ k」の上界側は統語モノイドで `O(k³)` 程度（k≤6 の計算）。tight でない。


---

<!-- source: 02_FORMAL_SCOPE.md -->

# 02 形式的な範囲の固定

## Definitions (fixed for this round)

Let `Σ` be a finite alphabet, `L ⊆ Σ*`. For `x ∈ Σ⁺`, `D_L(x) = {(u,v) ∈ Σ*×Σ* : uxv ∈ L}`.
`x, y ∈ Σ⁺` **collide** (`E_L(x,y)`) iff `D_L(x) ∩ D_L(y) ≠ ∅` and `D_L(x) ≠ D_L(y)`. `Γ_L` is the graph on `Σ⁺` with edge set `E_L`. Dead words (`D_L(x)=∅`) are isolated; deleting them changes neither `ω`, `χ` nor RS membership.

For a surjective semigroup morphism `s: Σ⁺ → S` with `S` finite, `L ∈ RS_s` iff `s(x)=s(y) ∧ D_L(x)∩D_L(y)≠∅ ⇒ D_L(x)=D_L(y)` (TCS #1 Def. hsubst; nonempty factors only). `RS = ⋃_s RS_s`. `μ(L) = min{|S| : L ∈ RS_s}` (∞ if none).
`ω(Γ_L) ≤ χ(Γ_L) ≤ μ(L)`; `ω = ∞` means arbitrarily large finite cliques; this is distinguished from an infinite clique.

**Four-sentence certificate.** `(x, y, (u,v), (r,s))` with `uxv, uyv ∈ L` and exactly one of `rxs, rys` in `L`. It refutes every typing with `s(x)=s(y)`; a `k`-clique of certificates gives `μ ≥ k`; no finite clique proves `L ∉ RS`.

**Sentence-level vs. factor-level.** A collision edge `{x,y}` is *sentence-level* if `x, y ∈ L` (they share `(ε,ε)`). For a CFG `G`, an edge is *constituent-level* if both `x,y` are yields of some nonterminals of `G` that occur in derivations of `L(G)`.

**Congruential (Clark 2010; TCS #1 §9.4).** `L ∈ CONG` iff `L = ⋃_{A∈I} L_G(A)` for a CFG `G` and finite `I` such that every `L_G(A)` lies in one syntactic class of `L`. `RS ∩ CFL ⊆ CONG` and `D_1 ∈ CONG \ RS` are `[KNOWN]` (TCS #1 Prop. 9.7).

## Observation levels (fixed before §4–8; never mixed in one table)

| level | input | typing | used for |
|---|---|---|---|
| O0 | raw strings | fixed finite `s` | RS itself |
| O1 | strings + lexical features given per word (homomorphic) | `s` factoring through a letter map | §5.2 lexicalisation |
| O2 | strings | finite-state computable local properties (still a finite `s`) | shape typings, window typings |
| O3 | strings + constituent boundaries / heads / dependencies | not a finite `s` on `Σ⁺` | constituent-restricted comparison (§6.3) only |
| O4 | target-dependent oracle (syntactic morphism, gold parse) | — | upper bounds only |

## Representation levels for the construction models (§4)

`surface words` / `projection to lexical classes` / `morpheme strings` / `tree yield` / `structured input` / `artificial bounded code`. Every model in 04 records which one it uses. All models in this round are **artificial models at the level "projection to lexical classes"**; none is claimed to equal a natural language.

## What is not claimed

- RS membership of a finite corpus says nothing (every finite language is regular, hence RS).
- `μ` is not innate knowledge, not processing load, not data size.
- Weak generative capacity only; no claim about structural descriptions unless stated.


---

<!-- source: 03_LITERATURE_AND_LINGUISTIC_TARGET.md -->

# 03 文献と言語学上の標的

取得状況：`[FULL TEXT]` 本文を読んだ / `[PARTIAL]` 本文の一部（自動抽出による要約を含む場合は明記）/ `[ABSTRACT ONLY]` / `[BIB ONLY]` / `[UNAVAILABLE]`。自動抽出（WebFetch の要約）を raw PDF 全文の通読とは記さない。Research-Library（private）は今回アクセスしていない。

## 1. 文献表

| 文献 | 書誌・URL | 状況 | 読んだ箇所・引用対象 | 今回の論点との関係 |
|---|---|---|---|---|
| Harris 1946, *From morpheme to utterance* | Language 22(3):161–183, doi 10.2307/410205（Cambridge Core 版） | `[ABSTRACT ONLY]`（抜粋） | 「単一形態素ではなく**形態素の列**の代入で発話を記述する」手続き | (i)：代入は単語だけでなく**任意の列**に適用された。RS が全因子を対象にすることは Harris の手続きに近い |
| Harris 1954, *Distributional structure* | Word 10(2–3):146–162 | `[PARTIAL]`（gwern 版の冒頭抜粋のみ） | 分布の定義 | 部分的な分布一致と完全一致の区別は本文未確認 |
| Wells 1947, *Immediate constituents* | Language 23:81–117 | `[BIB ONLY]`（Levine による紹介文経由） | 「単語と分布が平行する最大の列」を構成素とする代入テスト | (i)(ii)：構成素分析は代入テストを**構成素を見つけるため**に使う。非構成素の代入を一般化に使うわけではない |
| Chomsky 1957, *Syntactic Structures* §3.2 | Mouton；2nd ed. 2002、pp. 21–23 | `[PARTIAL]`（UPenn 版 PDF の自動抽出、§3.2 の該当箇所） | (10) i `aⁿbⁿ`、ii 鏡像 `XX^R`、iii コピー `XX`；(11) "If S1, then S2"、"Either S3, or S4"、"The man who said that S5, is arriving today"；入れ子による鏡像型の依存。厳密な証明は "Three models" に委ねると明記 | 04 で (10) の三言語を RS で分類した（`aⁿbⁿ` ∈ RS、`XX^R` ∉、`XX` ∉；中心標識つきでは鏡像 ∈、コピー ∉） |
| Clark & Eyraud 2007 | JMLR 8:1725–1745 | `[PARTIAL]`（JMLR PDF の自動抽出：§2 Def. 4, §3 Def. 8, §6.1, §7.3, §8.1–8.2） | §6.1 `{aⁿbⁿ:n>0}` は代入可能でない（`a`, `aab`）；Def. 4 の弱代入可能性は**任意の部分文字列**；§8.1 構成素を同定しない；§7.3 現実的な標本では極性疑問で過剰生成 | 01 の訂正 1 の根拠。(iv)：全因子代入が構成素同定を不要にするという設計そのものが、RS の障害が非構成素に現れる理由 |
| Clark 2010（congruential CFG, MAT 学習） | ICGI 2010, LNCS 6339 | `[ABSTRACT ONLY]`；定義は TCS #1 §9.4 の記述で確認 | 各非終端の収量が一つの統語類に入る文法 | 07 の構成素対照の基準。`RS∩CFL ⊆ CONG`、`D_1 ∈ CONG\RS`（TCS #1 Prop. 9.7）`[KNOWN]` |
| Yoshinaka 2015, *General perspective on distributionally learnable classes* | MoL 14, ACL W15-2308, pp. 87–98 | `[ABSTRACT ONLY]` | sort つき枠組み | 構成素つき（O3）代入は many-sorted 学習の特殊化の可能性が高い。新規性を主張しない |
| Shieber 1985 | Linguistics and Philosophy 8(3):333–343 | `[PARTIAL]`（講義資料・紹介文経由） | 準同型像と正規交差で `aᵐbⁿcᵐdⁿ` に帰着 | 06：**準同型像**は RS の否定を移送しない；正規切片は否定方向だけ移送する。Shieber の切片 `aᵐbⁿcᵐdⁿ` は RS（05 定理 E1） |
| Gibson & Thomas 1999；Vasishth, Suckow, Lewis & Kern 2010 | LCP 14；LCP 25(4), doi 10.1080/01690960903310587 | `[ABSTRACT ONLY]`（Vasishth 他は抄録と二次資料） | 二重中央埋め込みで中間の動詞句を欠く文が英語では読みやすく受理されがち、ドイツ語・オランダ語では逆 | 11：「義務的な解消 vs 任意の解消」の最小対（04 P1）と関係しそうに見えるが、**処理・受容性の現象であり文法の帰属ではない**。識別予測には使えない（11 で棄却理由） |
| Collins, Köcher & Zetzsche 2025 | MFCS 2025, LIPIcs 345:38, doi 10.4230/LIPIcs.MFCS.2025.38；arXiv:2410.00548 | `[PARTIAL]`（抄録と序論の抜粋） | 半線形集合の認識可能分離・Parikh オートマトンの正規分離が coNP 完全 | 07 の補題 F（素性枠 ⇒ 正規分離が必要）で、RS の判定が**正規分離可能性**の問題を含むことを示した。P1（有界の場合）の判定可能性の道具候補。具体的な定理の照合は未了 |
| 素性統語論（Adger 2003；GPSG Gazdar et al. 1985；HPSG；LFG；TAG/MCFG/CCG） | — | `[BIB ONLY]` | — | 本文を読んでいない。07 の素性の議論は**最小の人工モデル**に限定し、特定の枠組みの記述として主張しない |
| DLT（Gibson 1998/2000）、surprisal（Hale 2001, Levy 2008）、Hahn–Futrell–Gibson 系 | — | `[BIB ONLY]` | — | 11 で対照理論として名前だけ挙げる。予測の比較は定性的 |

## 2. 依頼文 (i)–(iv) への回答

**(i) 分布主義的推論が適用されたレベル。** Harris 1946 は単一形態素ではなく形態素の列を代入の対象にした（抜粋）。Wells 1947 の構成素分析は「単語と分布が平行する最大の列」を構成素とする（二次資料経由）。したがって歴史的には、**任意の列に対する代入が構成素を発見するための道具**であり、その出力（構成素）に対して代入による一般化を行う、という二段階だった。Clark–Eyraud 2007 はこの第一段を学習則そのものにした（構成素の同定を不要とした）。RS はこの Clark–Eyraud 型の学習則の安全性の条件である。

**(ii) 部分一致を完全一致に昇格させる条件は本質か。** Clark–Eyraud の弱代入可能性 → 統語合同の推論は、全因子に対する強い仮定で、自然言語では成立しないと著者自身が予想している（§7.3 の過剰生成の記述）。RS は有限型でこれを緩める。**構成素だけに制限した場合**、同じ推論は CONG（Clark 2010）の条件になり、`D_1`・if–then のような入れ子では障害が消える（07 命題 C）。したがって「部分一致 → 完全一致」は、全因子版では強すぎる特殊ケース、構成素版では標準的な仮定、と区別すべきである。

**(iii) 素性体系による分離。** 共有文脈を持ち分布が異なる表現を有限素性で分けられるのは、素性が文字列の**正規（認識可能）な関数**として計算できる場合に限る（07 補題 F：分離集合が正規分離可能であることが必要）。主要部が構成素の端にある場合（最初の名詞・最後の名詞、決定詞の一致）は認識可能。主要部が両側に無界の修飾を持つ中央にある場合は、括弧の対応が要り、認識不能になり得る（07、予想）。

**(iv) 既存理論で得られない予測。** 今回見つかった RS 固有の区別（04・05）は、すべて**全因子代入を行う学習者**についてのもので、構成素つきの分布学習（many-sorted）・範疇文法・最小文法では、同じ例で障害が消えるか、別の理由で同じ予測になる。人間の汎化について、既存の処理理論（DLT・surprisal・有界スタック）と異なる、検証可能な予測は得られなかった（11）。

## 3. 先行研究に先取りされている点・残る点

- 先取り：全因子代入の非安全性（Clark–Eyraud 2007 §6.1・§7.3）、構成素代入の安全性の条件（Clark 2010 の CONG）、構造つき学習（Sakakibara 1992 等、hierarchical の 02）、正規分離の計算量（Collins–Köcher–Zetzsche 2025）。
- 残る（今回の数学）：等式で定まる有界成分は一定サイズの形の typing で RS（チョムスキー階層と直交）、成分の重ね合わせによる核の不整合の障害（定理 U）、文レベル障害の補題、標識つき鏡像 ∈ RS／標識つきコピー ∉ RS、忠実な語彙化での μ の不変性と、情報を失う POS 化での双方向の不安定性。いずれも**言語学の文献に同等の主張は見当たらない**が、検索範囲は狭い（上の表のとおり）。「文献に存在しない」とは主張しない。


---

<!-- source: 04_CONSTRUCTION_ATLAS.md -->

# 04 構文アトラス（人工モデル）

**前提**：以下はすべて「語彙クラスへの射影」レベルの人工モデル（02 の表現レベル）。実際の言語と同値とは主張しない。肯定例・否定例は**モデルの所属**であって母語話者判断ではない。一次文献の文法記述（文法書）は今回取得していない（`[UNAVAILABLE]`）。言語学上の対応は「動機」であり、確認された事実ではない。

## 1. 系列ごとのモデルと分類

記号：`a,b` = 開き（名詞・if 等、素性 2 値）、`A,B` = 閉じ（対応する動詞・then 等）、`c` = 中心標識、`p` = 単文。RS 欄の根拠は 05 の番号。μ は 02 の定義。

| # | 系列（動機） | モデル `L` | CFL の下位クラス | RS | μ | 根拠 | 実際の言語との乖離 |
|---|---|---|---|---|---|---|---|
| 1a | 主語–動詞一致・右枝分かれ（英語の補文の連鎖） | `(a A \| b B)*` 型の正規言語 | REG | ∈ | 統語モノイド以下 | `[KNOWN]` REG⊆RS | 新規性なし（正のコントロール） |
| 1b | 一致＋中央埋め込み（ドイツ語・日本語型の動詞末尾の入れ子、各節に埋め込みは中央に一つ） | `nest = {u φ(u)^R}` | 線形・DCFL・一回転・VPL | **∈** | 2〜4（素性の数によらない） | 05 Prop. N | 実際は節の中に姉妹の埋め込み・付加詞・語順の揺れがある |
| 1c | 一致＋入れ子＋姉妹の埋め込み（関係節を主語と目的語の両方に持つ動詞末尾節） | `D_2` の型（`S → aSAS \| bSBS \| ε`） | DCFL・非線形・VPL | **∉**（非構成素の障害） | ∞ | TCS #1 `D_1` を正規フィルタで移送（06 R3） | 深さ 3 以上の中央埋め込みの容認度は低い（処理）。文法的所属は理論依存 |
| 1d | 素性の見かけ（開きと閉じの区別を失った POS 列） | 偶数回文 `{XX^R}` | 線形・非決定性 | **∉**（文レベル） | ∞ | 05 Cor. S.1、06 R2 | 1b を POS に潰すと得られる。表現の選択の産物 |
| 2 | 名詞句内部の一致（決定詞・形容詞・名詞の性数格） | 名詞句が正規なら REG；前置修飾が再帰的に名詞句を含む主要部中央型は 07 の素性枠 | REG または CFL | 端に主要部があれば ∈；中央型は **UNKNOWN**（予想：∉） | — | 07 補題 F、予想 F′ | ドイツ語の前置分詞句＋後置 PP は候補だが、決定詞が数・性を示すため端で決まる可能性が高い |
| 3a | 格・項構造（動詞末尾、入れ子の格枠） | `nest`（`a`=与格 NP、`A`=与格をとる動詞） | 1b と同じ | ∈ | 2〜4 | 05 Prop. N | 格の数・語順の自由を捨象 |
| 3b | 交差依存（スイスドイツ語・オランダ語の動詞群） | 語彙的な交差：中心標識つきコピー `{u c u}` | 非 CF | **∉**（文レベル） | ∞ | 05 Prop. M | 実際には中心標識はない（名詞列から動詞列への切り替えが見える：開き／閉じの区別に相当）。標識なしのコピー型は M の (b) と同じ理由で ∉ |
| 3c | 交差依存の計数切片（Shieber の正規交差像） | `aᵐbⁿcᵐdⁿ` | 非 CF | **∈** | ≤ 1+4·2⁴ | 05 E1 | Shieber の論証は準同型像＋正規交差を使う。像は RS の否定を移送しない（06 R4） |
| 4a | 再帰：右枝分かれ・左枝分かれ | REG | REG | ∈ | — | `[KNOWN]` | — |
| 4b | 再帰：中央埋め込み（一回転） | 1b | — | ∈ | — | — | — |
| 4c | 再帰：中央埋め込み＋姉妹 | 1c | — | ∉ | — | — | — |
| 5a | if–then（then 義務） | `L_if = L(S→aScS\|p)` | DCFL・非線形 | **∉**（非構成素 `(pc)^i a^i`） | ∞ | TCS #1 補題＋01 A4、05 Prop. C | 英語の then は任意 |
| 5b | if–then（then 任意。英語の実態に近い） | `L(S→aScS\|aSS\|p)` | CFL・曖昧 | **∉**（同じ族） | ∞ | `code/` item 11（bounded）＋A4 と同じ証明 | 句読点・語順・意味の制約を捨象 |
| 5c | if–then、未完の if の数 ≤ k | `L_if^{(k)}` | REG | ∈ | `k ≤ μ ≤ |Synt⁺|`（k≤6 で 14…504） | 01 A4′ | 処理上の上限を文法に入れたモデル |
| 6a | 等位（リスト） | REG | REG | ∈ | — | — | — |
| 6b | respectively 構文（計数のみ） | `aⁿbⁿ` | 線形 | ∈ | ≤ 1+2·4 | 05 E1 | 語彙的な対応を捨象 |
| 6c | respectively 構文（語彙的な対応、標識なし） | コピー型 | 非 CF | ∉ | ∞ | 05 Cor. S.1 と同型 | respectively の文法性は意味・語用論に依存。弱生成能力の対象として扱うのは疑問 |
| 7 | 長距離依存（wh–空所） | 単一の filler–gap は正規；複数の入れ子 filler–gap は 1b 型 | — | 単一：∈；入れ子：1b/1c に準ずる | — | — | **文字列言語では空所が見えない**。依存の対応は弱生成能力の外。今回は扱わない |
| 8 | 照応・束縛（人称・数・性の一致） | 1b 型の入れ子の一致として形式化可能 | — | **UNKNOWN** | — | — | 束縛は構造（c 統御）と指示に依存し、文字列の一致では表せない。扱わない |
| 9 | 音韻・形態の有限状態制約 | REG | REG | ∈ | — | `[KNOWN]` | 正のコントロール。新規性なし |
| 10 | 解消の任意性（開いた依存を閉じなくてもよい） | `nest_opt` | 1b と同じクラス | **∉**（文レベル） | ∞ | 05 Cor. S.1 | 文法として自然な実例は見つからない。中間 VP 欠落の錯覚（Gibson–Thomas 1999）は処理・受容性の現象で、文法ではない |

## 2. 最小対（05 §6）と統制

最も統制の効いた三対（両側が同じ字母、同じ古典的下位クラス）：

- **M1（解消の義務性）**：`nest ∈ RS` / `nest_opt ∉ RS`。両方 線形・DCFL・一回転・VPL。文法規則数 3 対 6（オーダーは同じ）。
- **M2（余剰）**：`{aⁿbⁿ} ∈ RS` / `{aⁿbᵐ : n≥m} ∉ RS`。両方 線形・DCFL・一カウンタ・VPL。
- **M3（姉妹）**：`Δ* ∈ RS` / `D_1 ∉ RS`。両方 DCFL・非線形・VPL。

**読み**：RS の境界は、線形性・決定性・可視性・一カウンタ・一回転のいずれとも一致しない。三対が示す区別は、(1) 開いた依存を閉じずに文を終えられるか（M1, M2）、(2) 無界の深さで姉妹の依存が並ぶか（M3）、である。

**重要な非対称**：M1・M2 の障害は**文そのもの**（`aⁱ` は文）に現れ、どの文法でも開始記号の構成素に現れる（05 補題 S）。M3 の障害は**非構成素**（`bⁱaⁱ`：i 個閉じて i 個開く）にしか現れず、構成素どうしの代入には現れない（05 Prop. C）。

## 3. 「本来の現象を取り除かないと正側が作れない」場合の記録

- 1b（中央埋め込みの一致）を ∈ RS にするには、**姉妹の埋め込みを禁止**する必要がある（1c にすると ∉）。これは自然言語の動詞末尾節の実態に反する。→ 一致そのもの（有限素性）は問題でなく、**無界の深さでの姉妹**が障害を作る、という負の結果として記録。
- 3b を ∈ RS の側に寄せるには、語彙的な対応を捨てて計数切片（3c）にする必要がある。→ RS の判定は「計数」と「語彙的な同一性」を区別する。
- 5a/5b は then の有無にかかわらず ∉。if–then を ∈ にするには深さの上限（5c）が必要で、μ は深さとともに増える。

## 4. 仮説 H_A–H_D の判定

| 仮説 | 判定 | 根拠 |
|---|---|---|
| H_A（同じ環境に異なる数の未解消依存を持ち越せることが障害） | **支持**（ただし二種類に分かれる）。開いたまま文を終えられる（M1, M2）→ 文レベルの障害。閉じてから開き直す因子（M3, if–then）→ 非構成素の障害 | 05 補題 S、Prop. C |
| H_B（構文の重なり） | **形式的に成立**：RS は和で閉じない（A5-R、`{aⁿbⁿ}∪{aⁿb²ⁿ}`）。障害の条件は**核の不整合**（一方が合計に、他方が個別の数に感応する）。核が同じでオフセットだけ違う重なり（`{aⁿbⁿ}∪{aⁿbⁿ⁺¹}`）は周期的な型で救える。**自然な実例は見つからない**（計数比の異なる二構文が必要。自然言語は計数比を課さないという一般的観察と整合） | 05 定理 U、Prop. U′ |
| H_C（境界の可視性） | **可視性だけでは不十分**（`D_1` は VPL で ∉）。可視性＋一回転（姉妹なし）なら十分（Prop. N）。可視性を失う POS 化は ∈ を ∉ に変え得る（06 R2） | 05 Prop. N、06 |
| H_D（有限の残余型と無限の文脈） | 一回転の入れ子では依存を閉じた後の残余は符号つき剰余一つで決まり、型は 4 個で足りる（Prop. N）。残余が無界個並ぶ（姉妹）と有限型は不可能 | 05 Prop. N、`D_1` |


---

<!-- source: 05_SEPARATION_THEOREMS.md -->

# 05 分離定理（定義・定理・証明は英語）

Labels: `[KNOWN]`, `[PROVED IN THIS RUN]` (self-checked only; no independent referee), `[CONDITIONAL]`, `[COUNTEREXAMPLE]`, `[CONJECTURE]`, `[EXPERIMENT ONLY]`. Bounded machine checks: `code/check_audit_and_pairs.py` (32/32 pass), `code/check_extra.py`.

Notation as in 02. For a finite sequence of distinct letters `β = (b_1,…,b_n)` write `B_β = b_1* b_2* ⋯ b_n*` and, for `w ∈ B_β`, `ψ_β(w) ∈ ℕ^n` for its exponent vector.

---

## 1. Equality components are always in RS

**Definition (equality component).** Given `β`, an integer matrix `A ∈ ℤ^{q×n}`, `c ∈ ℤ^q` and `J ⊆ [n]`, put
`L(β,A,c,J) = { w ∈ B_β : Aψ_β(w) = c, ψ_β(w)_j ≥ 1 (j ∈ J), ψ_β(w)_j = 0 (j ∉ J) }`.

**Definition (shape typing).** For `x ∈ Σ⁺` put `σ_β(x) = 0` if `x ∉ B_β`, and otherwise `σ_β(x) = (fst(x), lst(x), alph(x))`. With `0` absorbing, `σ_β(xy)` is `0` if either factor is `0` or if `lst(x)` comes strictly after `fst(y)` in `β`, and is `(fst(x), lst(y), alph(x) ∪ alph(y))` otherwise. Hence `ker σ_β` is a semigroup congruence and `σ_β` is a morphism onto a finite semigroup with `|im σ_β| ≤ 1 + n·2^{n}`, independent of `A, c, J`.

**Theorem E1** `[PROVED IN THIS RUN]`. Every equality component `L = L(β,A,c,J)` belongs to `RS_{σ_β}`.

*Proof.* Let `x, y ∈ Σ⁺` with `σ_β(x) = σ_β(y) ≠ 0` and a common context `(u,v)`. Since `β` consists of distinct letters, for any `(u',v')` we have `u'xv' ∈ B_β` iff `u', v' ∈ B_β`, `lst(u') ⪯ fst(x)` and `lst(x) ⪯ fst(v')` in the order of `β` (empty words impose nothing); this depends on `x` only through `fst(x), lst(x)`. For `u'xv' ∈ B_β`, `ψ(u'xv') = ψ(u') + ψ(x) + ψ(v')` and the support of `ψ(u'xv')` is `alph(u') ∪ alph(x) ∪ alph(v')`. From `uxv, uyv ∈ L` we get `A(ψ(u)+ψ(x)+ψ(v)) = c = A(ψ(u)+ψ(y)+ψ(v))`, hence `Aψ(x) = Aψ(y)`. Therefore, for every `(u',v')`, the three conditions defining `u'xv' ∈ L` (block order, support, `A`-equation) hold iff they hold for `u'yv'`. So `D_L(x) = D_L(y)`. If `σ_β(x) = σ_β(y) = 0` then `D_L(x) = D_L(y) = ∅`. ∎

**Corollary E1.1** `[PROVED IN THIS RUN]`. `{aⁿbⁿ}`, `{aⁿbⁿcⁿ}`, `{aⁿbᵐcⁿdᵐ}` (the counting slice in Shieber 1985), and both components `L1 = {c^{X+Y}a^Xb^Y}`, `L2 = {ea^Xb^Yg^Yh^X}` of A5-R are in RS, each with `μ ≤ 1 + n2^n`. In particular, within bounded languages, RS membership is independent of the Chomsky hierarchy: it contains non-context-free languages, while `D_1`, if–then and CTR (deterministic CFLs) lie outside.

*Remark.* `{aⁿbⁿ}` is **not** Clark–Eyraud substitutable (`a`, `aab` share `(ε,b)` and are separated by `(ε,abb)`; Clark–Eyraud 2007 §6.1) `[KNOWN]`; this corrects a statement in earlier project records (01 §4).

---

## 2. Sentence-level obstructions

**Lemma S (sentence-class lemma)** `[PROVED IN THIS RUN; elementary]`. If `L` contains an infinite set `W` of words that are pairwise not syntactically congruent, then (a) `L ∉ RS`, and (b) `L ∉ CONG`.

*Proof.* (a) Any two words of `W` share the context `(ε,ε)`; being non-congruent, they have different distributions, so `W ∩ Σ⁺` is an infinite clique of `Γ_L`; apply TCS #1 Lemma finite-monoid-obstruction. (b) If `L = ⋃_{A ∈ I} L_G(A)` with `I` finite and each `L_G(A)` inside one congruence class, the words of `L` meet at most `|I|` classes. ∎

**Corollary S.1** `[PROVED IN THIS RUN]`. The following are outside RS and outside CONG, with the displayed infinite non-congruent sets of *sentences*:
| language | sentences | separating contexts |
|---|---|---|
| `{aⁿbᵐ : n ≥ m}` | `aⁱ` | `(ε,bⁱ)` |
| `nest_opt = {s·u·φ(u)^R : s,u ∈ {a,b}*}` | `aⁱ` | `(ε,Aⁱ)` |
| even palindromes `{XX^R}` | `ab^{2k}a` | `(ab^{2k}a, ε)`: `ab^{2k}a·ab^{2j}a` is a palindrome iff `j = k` |
| marked copy `{u c u}` | `ucu`, `u` primitive | `(u,u)`: `uu' = u'u` forces `u, u'` to be powers of one word |
| `{aⁿbⁿ} ∪ {aⁿb²ⁿ}` | `aᵏbᵏ` | `(a^r, b^{k+2r})` (in the second component) |
| CTR (TCS #1) | `↑ⁱ` | `(ε, ↓ⁱ)` |

In each case the obstruction is visible on sentences, hence on constituents of every grammar for the language (the start symbol's yields).

---

## 3. One-turn visible nesting and marked centres

Let `Γ` be finite, `φ: Γ → Γ'` a bijection onto a disjoint alphabet ("closers").

**Proposition N** `[PROVED IN THIS RUN]`. `nest_φ = {u φ(u)^R : u ∈ Γ*}` belongs to `RS_τ`, where `τ(x) ∈ {O, C, OC, 0}` records whether `x ∈ Γ⁺`, `x ∈ Γ'⁺`, `x ∈ Γ⁺Γ'⁺`, or otherwise. `|im τ| = 4` for every `|Γ|`; `μ(nest_φ) ≥ 2` (trivial typing fails: `(a, aaA, (ε,A), (ε,aAA))`).

*Proof.* Write `φ̄(w) = φ(w)^R`. (i) Mixed factors `x = st`, `s ∈ Γ⁺`, `t ∈ Γ'⁺`: `uxv ∈ nest_φ` iff `u ∈ Γ*`, `v ∈ Γ'*` and `tv = φ̄(us)`. If `|s| ≥ |t|` this holds iff `s = s₁s₂` with `t = φ̄(s₂)` and `v = φ̄(us₁)`; if `|s| < |t|` iff `t = φ̄(s)t₁` and `t₁v = φ̄(u)`. So `D(x)` is empty or determined by a signed remainder `ρ(x) ∈ {L}×Γ* ∪ {R}×Γ'*`. If `x, y` share `(u,v)` and `ρ(x) = (L,s₁)`, `ρ(y) = (L,s₁')`, then `φ̄(us₁) = v = φ̄(us₁')`, so `s₁ = s₁'`; if `ρ(x) = (L,s₁)`, `ρ(y) = (R,t₁')`, then `|v| = |u| + |s₁|` and `|t₁'| + |v| = |u|`, so both remainders are empty and `ρ(x) = ρ(y)`; the case `(R,R)` is symmetric. Equal remainders give equal distributions. (ii) Opener-only `s, s'` sharing `(u,v)`: write `v = v₁v₂` with `v₁ ∈ Γ*`, `v₂ ∈ Γ'*`; then `v₂ = φ̄(usv₁) = φ̄(us'v₁)` gives `s = s'`. Closer-only factors are symmetric. (iii) Different `τ`-types are not compared. ∎

**Proposition M** `[PROVED IN THIS RUN]`. (a) The marked mirror `{u c u^R : u ∈ {a,b}*}` is Clark–Eyraud substitutable (trivial typing, `μ = 1`). (b) The marked copy `{u c u}` is not in RS (Corollary S.1).

*Proof of (a).* `c`-free factors never share a context with each other: if `uxv, uyv` are in the language with `x, y` `c`-free and, say, `c` in `v = v₁cv₂`, then `v₂ = (uxv₁)^R = (uyv₁)^R` forces `x = y` (similarly for `c ∈ u`). A `c`-free and a `c`-containing factor never share a context (the shared context would contain no `c`, so `uxv` would have no `c`). Factors containing `c` once: the argument of Proposition N (i) with `φ = id` and the marker in place of the turn. Factors with `≥ 2` `c`'s are dead. ∎

**Reading.** With a visible centre, *nested* lexical identity (mirror) is distributionally safe even with the trivial typing, but *crossing* lexical identity (copy) is not, even though the counting slices of both are in RS (Theorem E1). Chomsky's (1957, §3.2) three languages split as: `aⁿbⁿ ∈ RS`, `XX^R ∉ RS`, `XX ∉ RS`; with a centre marker: mirror `∈ RS`, copy `∉ RS`.

---

## 4. Constituent localisation for if–then and Dyck

**Proposition C** `[PROVED IN THIS RUN for L_if; KNOWN for D_1 (TCS #1 §9.4)]`. In `L_if = L(S → aScS | p)` every sentence is syntactically congruent to `p`; in `D_1` every Dyck word is congruent to `λ`. Consequently both languages are congruential with a single nonterminal, and **every collision edge of `Γ_{L_if}` and `Γ_{D_1}` has an endpoint that is not a sentence (not a constituent of the standard grammar)**. The A4 family `(pc)^i a^i` and the Dyck family `b^i a^i` consist of non-constituents.

*Proof for `L_if`.* `L_if` is accepted by the deterministic pushdown automaton with stack alphabet `{S, c}`, initial stack `S`, transitions `a: S ↦ ScS`, `p: S ↦ ε`, `c: c ↦ ε`, all other moves rejecting; acceptance by empty stack at the end. By induction on derivations, a sentence `w`, read from a stack `Sγ`, never inspects `γ` and ends in `γ`; read from a stack with top `c` or from the empty stack it rejects at its first letter (which is `a` or `p`). The letter `p` has exactly the same action. Hence `uwv ∈ L_if ⇔ upv ∈ L_if`. Since `S` is the only nonterminal, its yields are the sentences. ∎

`code/check_audit_and_pairs.py` item 12 confirms the bounded version for sentences of length ≤ 9 (contexts ≤ 7) and Dyck words ≤ 8 (contexts ≤ 10).

---

## 5. Superposition of constructions: kernel incompatibility

Let `L = L_1 ∪ ⋯ ∪ L_r`, `L_k = L(β_k, A_k, c_k, J_k)`. Letters may be shared between components and may occur in different orders. A letter is *private to `k`* if it occurs in `β_k` and in no other `β_l`.

**Theorem U (obstruction)** `[PROVED IN THIS RUN]`. Suppose there are `i ≠ j` and a sequence `γ = (g_1,…,g_m)` that is a contiguous segment of both `β_i` and `β_j`, and `d ∈ ℤ^m` with `A_i|_γ d = 0 ≠ A_j|_γ d` (columns of `γ`). Write `w(z) = g_1^{z_1}⋯g_m^{z_m}`. Assume the **joint-liveness condition**: for all `T, P ≥ 1` there is `z ∈ ℕ^m` with `z ≥ T𝟙`, `z + Pd ≥ T𝟙`, `D_{L_i}(w(z)) ≠ ∅`, and some `(r,s) ∈ D_{L_j}(w(z))` such that `rs` contains a letter private to `j`. Then `L ∉ RS`.

*Proof.* Let `s: Σ⁺ → S` be a finite semigroup morphism. Pick `T, P ≥ 1` with `s(g)^T = s(g)^{T+P}` for all letters `g`; then `s(g^{e}) = s(g^{e'})` whenever `e, e' ≥ T` and `e ≡ e' (mod P)`. Take `z` from the joint-liveness condition and `z' = z + Pd`. Then `s(w(z)) = s(w(z'))`. Both words lie in `B_{β_i}` with the same shape, and `A_iψ(w(z')) = A_iψ(w(z)) + P·A_i|_γ d = A_iψ(w(z))`, so by the proof of Theorem E1 `D_{L_i}(w(z)) = D_{L_i}(w(z'))`, which is nonempty: the two words share a context in `L`. Let `(r,s)` be as in the hypothesis. `r w(z) s ∈ L_j`. Since `rs` contains a letter private to `j`, `r w(z') s ∈ L` forces `r w(z') s ∈ L_j`; but `A_jψ(r w(z') s) − A_jψ(r w(z) s) = P·A_j|_γ d ≠ 0`, so `r w(z') s ∉ L_j`. Thus the distributions differ and `L ∉ RS_s`. ∎

*A5-R is an instance.* `γ = (a,b)`, `d = (1,−1)`, `A_1|_γ = (−1,−1)` (from `#c − #a − #b = 0`), `A_2|_γ = I_2` (from `#a − #h = 0`, `#b − #g = 0`); `e` is private to `L2`; joint liveness holds with `z = (T', T')` for any `T' ≥ T + P` (contexts `(c^{2T'},ε)` and `(e, g^{T'}h^{T'})`). This reproves A5-R (ii) and isolates its mechanism: **one construction is sensitive only to the total `#a + #b`, the other to each count separately.**

**Repair of A5-R (iii)** `[PROVED IN THIS RUN]`. Cross-component sharing in A5-R occurs only at `(ε,ε)` between a sentence of `L1` (contains `c`) and a sentence of `L2` (contains `e`), which have different shapes; the old proof's restriction to a same-shape infinite subclique removes these edges, after which its argument applies verbatim. So `Γ_{A5-R}` has no infinite clique, while `ω = ∞` (cliques `{a^k b^{n−k}}` of size `n+1`, verified for `n ≤ 8`).

**Proposition U′ (compatible kernels, offset superposition)** `[PROVED IN THIS RUN]`. `L = {aⁿbⁿ} ∪ {aⁿb^{n+1}}` is in `RS_{σ_{ab} × ζ_3}` where `ζ_3(x) = (#_a x − #_b x) mod 3`; it is not in `RS_{σ_{ab}}` (certificate `(ab, abb)`).

*Proof.* For non-dead `x` of a given shape, `D(x)` is determined by `δ(x) = #_a x − #_b x` through `δ(u)+δ(x)+δ(v) ∈ {0, −1}`. A shared context forces `|δ(x) − δ(y)| ≤ 1`; equal residues mod 3 then force `δ(x) = δ(y)`. ∎

**Conjecture P1-eq** `[CONJECTURE]`. For a finite union of equality components, `L ∈ RS` iff no pair `(i,j)` admits a kernel-incompatible, jointly live witness (in a form without the private-letter assumption) iff `ω(Γ_L) < ∞`. Proposition U′ indicates that compatible kernels with different offsets are handled by a periodic refinement; the obstacle to a proof is the same as N1 of the strategy review: the liveness sets `{z : D_{L_k}(w(z)) ≠ ∅}` are semilinear and can vanish along the segment.

---

## 6. Minimal pairs (summary; details in 04)

| pair | RS side | non-RS side | controlled | obstruction type |
|---|---|---|---|---|
| **M1 discharge** | `nest` (Prop. N) | `nest_opt` (Cor. S.1) | same alphabet; both linear, deterministic, one-turn, visibly pushdown | sentence-level (optional discharge) |
| **M2 slack** | `{aⁿbⁿ}` (E1) | `{aⁿbᵐ : n ≥ m}` (Cor. S.1) | same alphabet; both linear, deterministic, one-counter, VPL with `a` call / `b` return | sentence-level |
| **M3 sisters** | `Δ* = (aⁿbⁿ)*` (TCS #1) | `D_1` (TCS #1) | same alphabet; both deterministic, non-linear, VPL | non-constituent (Prop. C) |
| M4 nesting vs crossing with centre | marked mirror (Prop. M) | marked copy | same alphabet; both unambiguous; copy is not CF (not controlled) | sentence-level |
| M5 superposition | `{aⁿbⁿ}` | `{aⁿbⁿ} ∪ {aⁿb²ⁿ}` | same alphabet; both linear; union is not deterministic (not controlled) | sentence-level |
| M5′ | `L1` | `L1 ∪ L2` (A5-R) | union is deterministic and linear | non-constituent (via Theorem U) |

M1–M3 are controlled for the standard subclasses (linear / DCFL / one-counter / VPL / one-turn) on both sides; the RS boundary therefore is **not** any of these classical boundaries.


---

<!-- source: 06_REPRESENTATION_AND_TRANSFER.md -->

# 06 表現依存性と移送

## 1. 既知の閉包（確認のみ、発見に数えない）

TCS #1 Prop. finite-info-closure（main@04b687c で本文確認）`[KNOWN]`：(ii) `L ∈ RS∩CFL ⇒ L∩R ∈ RS∩CFL`（`R` 正規）、(iii) 任意の（消去を含む）準同型 `φ` について `L ∈ RS ⇒ φ⁻¹(L) ∈ RS`。いずれも型付けを取り替える。対偶として：

- `L ∩ R ∉ RS ⇒ L ∉ RS`、`φ⁻¹(L) ∉ RS ⇒ L ∉ RS`（移送原理。`[KNOWN]` の直接の系）。

## 2. 命題（英語）

**Proposition R1 (faithful lexicalisation)** `[PROVED IN THIS RUN; direct corollary of KNOWN closure]`. Let `λ: Σ → Γ` be a surjective letter-to-letter map (word ↦ lexical category), `L_Γ ⊆ Γ*` and `L_Σ = λ⁻¹(L_Γ)` (grammaticality depends only on the category string). Then `L_Σ ∈ RS ⇔ L_Γ ∈ RS`, and `μ(L_Σ) = μ(L_Γ)`.

*Proof.* `λ` is non-erasing, so for `L_Γ ∈ RS_s` the typing `s∘λ` maps `Σ⁺` into `S` and `L_Σ ∈ RS_{s∘λ}` (closure (iii)); hence `μ(L_Σ) ≤ μ(L_Γ)`. Choose a section `ι: Γ → Σ` with `λ∘ι = id`; then `ι⁻¹(L_Σ) = (λ∘ι)⁻¹(L_Γ) = L_Γ`, and closure (iii) gives `L_Γ ∈ RS_{t∘ι}` for `L_Σ ∈ RS_t`, so `μ(L_Γ) ≤ μ(L_Σ)`. ∎

**Proposition R2 (lossy abstraction is unstable in both directions)** `[PROVED IN THIS RUN]`.
(a) A letter-to-letter, non-erasing merge can destroy RS: `nest ∈ RS` (05 Prop. N), but merging closers with openers (`A ↦ a`, `B ↦ b`) maps `nest` onto the even palindromes, which are not in RS (05 Cor. S.1). Bounded check: image = even palindromes for length ≤ 8.
(b) A merge can create RS: even palindromes `∉ RS`, merging `b ↦ a` gives `(aa)*`, regular.
(c) Erasure can destroy RS: the marked mirror is Clark–Eyraud substitutable (05 Prop. M), erasing `c` gives the even palindromes.
Hence direct homomorphic images (as in a many-to-one POS projection that loses grammatical information, or Shieber's homomorphism `f`) transfer neither membership nor non-membership.

**Proposition R3 (regular slices transfer only non-membership)** `[PROVED IN THIS RUN]`. A slice in RS says nothing about the whole: the marked copy `{ucu}` is not in RS, but `{ucu} ∩ a*b*ca*b* = {aⁿbᵐcaⁿbᵐ}` is an equality component, hence in RS (05 E1). Likewise the counting slice `aᵐbⁿcᵐdⁿ` of a cross-serial construction is in RS while lexical crossing is not.

**Proposition R4 (codes)** `[PROVED IN THIS RUN, one direction]`. If `φ: Σ* → Δ*` is an injective non-erasing morphism (a code), then `φ(L) ∈ RS ⇒ L ∈ RS`, since `L = φ⁻¹(φ(L))`. The converse is `[CONJECTURE]` for comma-free uniform codes and open in general (factors of `φ(L)` may straddle code-word boundaries).

**Observation R5 (brackets)** `[PROVED IN THIS RUN from 05]`. Adding one visible marker can move a language into RS (even palindromes `∉`, marked mirror `∈`), but full visible bracketing does not suffice (`D_1` is visibly pushdown and `∉ RS`). What matters in the examples is (i) whether the surface makes the *turn* between opening and closing visible, and (ii) whether the structure is one-turn (no sisters at depth).

## 3. §5.2 の個別事例への回答

1. **タグの消去・統合**：R2。自然な POS 化（開き＝名詞と閉じ＝動詞を同じクラスに潰すことは普通はしないが、素性の消去は普通に行う）で RS の分類は両方向に変わり得る。**RS の主張は、文法性を完全に決める（忠実な）表現レベルでしか意味を持たない**（R1）。
2. **有限ラベルの出所**：語彙ラベル（各語に固定）は R1 の範囲内で無害。文全体の解析結果から付けたラベル（構成素の境界・主要部）は O3/O4 の情報で、有限ラベルでも有限 observer ではない。今回は O3 を 07 の対照にのみ使う。
3. **括弧の付加**：R5。括弧の整合性そのものが新しい衝突を作る（`D_1`）。「符号化次第で何でも RS にできる」は証明していないし、成り立たない（R1：忠実な語彙化では不変）。
4. **同じ構造の独立な表層化**：動詞末尾の入れ子（1b）は、開きと閉じが表層で区別される限り `nest` 型で ∈。区別されない表層化では偶数回文型で ∉。不一致が測っているのは**統語構造の差ではなく、表層が開き／閉じの極性を示すかどうか**（hierarchical round の「極性」の結果と整合）。

## 4. 旗艦候補 T_bridge の評価

- 得られた移送定理（R1, R3 の否定方向）は**既知の閉包の直接の言い換え**。依頼文の基準により旗艦にしない。
- 「自然な符号化で分類が恣意的になる」強い反例は**得られなかった**：忠実な語彙化では不変（R1）。不安定なのは情報を失う抽象化だけ（R2）。したがって RS を分類軸とする構想は、表現の問題だけでは棄却されない。
- ただし自然言語について「L ∉ RS」を主張するには、Chomsky (1957)・Shieber (1985) 型の論証（正規切片＋一語一記号の語彙化）を、**準同型像ではなく逆像の形で**組み直す必要がある。これは `D_1` 型の切片（1c）について可能だが、その切片の文法性（深さ 3 以上の中央埋め込みと姉妹）を言語理論の仮定として受け入れることになる。新しい経験的内容はない。


---

<!-- source: 07_FEATURES_AND_LEARNING.md -->

# 07 素性・学習・構成素との接続

## 1. 有限素性はなぜ RS を保証しないか（最小モデルでの答え）

**観察 7.1** `[PROVED IN THIS RUN, from 05]`。一回転の入れ子 `nest_φ`（05 Prop. N）では、安全な typing `τ` は**一致素性を一切見ない**（`a` と `b`、`A` と `B` を区別しない 4 値）。素性の数 `|Γ|` を増やしても `μ ≤ 4`。一方、同じ素性体系で姉妹の埋め込みを許すと（`D_{|Γ|}`、正規フィルタで `D_1` に帰着）、**どんな有限 typing でも不可能**。

したがって、最小モデルの範囲で「素性が有限なのに RS 外」の原因は素性ではなく、**同時に開いている依存の配置**（深さ方向に姉妹が並ぶこと、または開いたまま文が終わり得ること）である。逆に、素性が無限に必要になる（素性で救える）わけでもない：`D_1` には素性が一つもない。

**比較（限定的）**：どの追加情報があれば安全になるか。
| 追加情報 | `D_1`・if–then | `nest_opt` | 根拠 |
|---|---|---|---|
| 有限の語彙素性 | 不可 | 不可 | 05 |
| 可視の極性＋高さ（双巡回、無限 observer） | 可 | 見込み（高さで未解消の数を区別）`[UNVERIFIED]` | `D_1`・if–then は hierarchical N3・P1・P2（今回は再検証していない）。`nest_opt` は検討していない |
| 構成素の境界（O3）、正しい範疇 | 可（全ての文が同値） | 文の範疇を無限個に分ける必要がある（`aⁱ` が互いに非同値）→ 有限範疇では不可 | 05 Prop. C、補題 S |

## 2. 素性の伝播と正規分離

**Lemma F (feature frame)** `[PROVED IN THIS RUN; elementary]`. Let `X₊, X₋ ⊆ Σ⁺` and contexts `(u₀,v₀)`, `(u₁,v₁)` such that for every `x ∈ X₊ ∪ X₋`: `u₀xv₀ ∈ L`, and `u₁xv₁ ∈ L ⇔ x ∈ X₊`. If `L ∈ RS_s`, then `s(X₊) ∩ s(X₋) = ∅`; hence `s⁻¹(s(X₊))` is a recognisable set separating `X₊` from `X₋`. Consequently, if `X₊` and `X₋` are not separable by any regular language, `L ∉ RS`.

*Proof.* `x ∈ X₊`, `y ∈ X₋` share `(u₀,v₀)` and are separated by `(u₁,v₁)`; a safe `s` must give them different types. ∎

**言語学的な読み**：`X_±` を「単数主要部の名詞句／複数主要部の名詞句」、`(u₀,v₀)` を一致のない環境（過去形の動詞など）、`(u₁,v₁)` を一致のある環境とする。RS であるためには、**名詞句の数が文字列の正規な性質として決まる**（正規分離可能）ことが必要。

- 主要部が構成素の端にある場合（英語型の「最初の名詞」、主要部末尾型の「最後の名詞」）、その素性は左零・右零の帯への準同型で計算でき、正規 `[PROVED IN THIS RUN, elementary]`：`first(xy) = first(x)` if defined else `first(y)` は結合的。
- 決定詞などが素性を端で標示する場合も正規。
- **予想 F′** `[CONJECTURE]`：主要部が中央にあり、両側に再帰的な修飾（名詞を含む前置修飾句と後置修飾句）があり、素性が主要部の名詞にだけ標示されるモデルでは、`X₊, X₋` は正規分離不能で、Lemma F により RS 外。証明は未完（括弧の対応で主要部を特定する必要があることの形式化が残る）。Collins–Köcher–Zetzsche (2025) 型の分離判定の道具が関係し得るが、照合は未了。

この節の意味：**RS の判定は、素性の「数」ではなく、素性が文字列のどこから読めるか（正規に読めるか）を問う**。これは素性統語論の「有限素性＋構造による伝播」との接点だが、素性統語論の文献を本文で読んでいないため、既存の議論との比較は行わない。

## 3. 構成素限定の代入（§6.3）

二つの版を区別する。

- **C-occ**（文脈も構成素の出現位置に限る）：文法 `G` を与えると、同じ範疇の収量を同じ範疇の文脈に代入することは定義上つねに安全。分布学習としては many-sorted（Yoshinaka 2015）の特殊化と考えられ、新規性を主張しない。比較対象として空虚。
- **C-full**（代入する文字列は構成素に限るが、分布は全文脈）：`G` が congruential（Clark 2010）なら同じ範疇どうしは安全。

**Theorem C-sep (constituent localisation of nesting obstructions)** `[PROVED IN THIS RUN for L_if; KNOWN for D_1]`. For `L ∈ {D_1, L_if}` with their one-nonterminal grammars: (i) no finite typing makes full-factor substitution safe (`L ∉ RS`); (ii) C-full substitution within the single category is safe with the trivial typing (all sentences are congruent, 05 Prop. C); (iii) every RS obstruction (indeed every collision edge) involves a non-constituent factor.

**Theorem C-persist** `[PROVED IN THIS RUN]`. For the languages of 05 Cor. S.1 (`{aⁿbᵐ : n≥m}`, `nest_opt`, palindromes, copy, `{aⁿbⁿ}∪{aⁿb²ⁿ}`, CTR), every CFG (where applicable) has its start-symbol yields falling into infinitely many congruence classes, so C-full substitution with finitely many categories is unsafe; the obstruction is constituent-level.

**分類（例の範囲での三分法）**
| 類 | 条件 | 例 | 言語学上の意味（モデル内） |
|---|---|---|---|
| (R) | `L ∈ RS` | REG、`nest`、`{aⁿbⁿ}`、`Δ*`、marked mirror、等式成分 | 有限型の全因子代入が安全 |
| (N) | `L ∈ CONG \ RS` | `D_1`、`D_k`、if–then | 障害は非構成素だけ。構成素代入なら安全 |
| (S) | `L ∉ CONG` | 05 Cor. S.1 | 文そのものが無限個の分布類に分かれる |

`RS ∩ CFL ⊆ CONG`（TCS #1 Prop. 9.7）`[KNOWN]` により (R)–(N)–(S) は排他的で全てを尽くす（CFL の範囲で）。(N) と (S) の区別は既存の CONG と RS の差・CONG の補集合そのものであり、**新しいのは例の割り当てと、(N) が「姉妹つきの入れ子」、(S) が「解消の任意性・語彙的交差・計数比の重ね合わせ」に対応するという観察**。

**強い反証の判定（依頼文 §6.3）**：自然言語の動機を持つ入れ子の障害（if–then、Dyck 型）は**すべて非構成素の部分文字列から生じ、構成素の代入には現れない**。これは「RS の言語学的重要性」に対する強い反証に該当する。構成素レベルに現れる障害（類 S）は、自然言語で文法的に実在する例が見つからない構造（開いた依存を残して文を終える、語彙的な交差を中心標識の両側で照合する、計数比の異なる二構文の重ね合わせ）に対応する。ただし語彙的交差（3b、スイスドイツ語型）は実在の候補で、そこでは表層が中心を標識しないため、`nest` に対する偶数回文と同様に表現次第で分類が変わる（06）。

## 4. 学習器の比較（§6.2）

| 学習器 | 入力 | 観測 | 仮説 | 保証 | RS との関係 |
|---|---|---|---|---|---|
| Clark–Eyraud（無型） | 正例 | O0 | CFG | CE 代入可能なら同定 | RS の自明 typing の場合 |
| TCS #1 Rec_s | 正例 | O0＋固定有限 `s` | CFG | `L ∈ RS_s∩CFL` なら同定・多項式時間 `[KNOWN]` | RS_s そのもの |
| 有限サイズ上限 `m` の `s` の選択 | 正例 | O0 | 和クラス | 上限固定で一つの普遍 observer に吸収（strategy review 系 A2）`[KNOWN]` | `μ ≤ m` |
| C-full（構成素限定、正しい範疇） | 正例＋構成素 | O3 | CFG | `G` が congruential なら安全 | (R)∪(N) で安全 |
| many-sorted / 木つき学習 | 構造つき | O3 | 木文法 | Sakakibara 1992 等 `[KNOWN]` | RS と無関係に安全 |
| n-gram（bigram 閉包） | 正例 | O0 | 正規 | 局所的 | 実験で両側とも過剰生成（10） |

注意：RS 外でも代入を控えれば過剰生成は避けられる（学習不能を意味しない）。RS 内でも未知の `s` の一様同定は Gold の障壁にかかる（REG ⊆ RS）`[KNOWN]`。`μ` は認知負荷・データ量と同一ではなく、今回それらを結ぶ定理はない。


---

<!-- source: 08_CHARACTERIZATION_TARGETS.md -->

# 08 RS∩CFL の数学的核心と逆向き対応表

## 1. 今回得た部分結果（05）

- 等式成分は一定サイズの形 typing で RS（定理 E1）`[PROVED]`。
- 等式成分の和：核の不整合＋同時の生存（＋私有文字）⇒ RS 外（定理 U）`[PROVED]`。核が同じでオフセットだけ違う例は周期的な型で RS（Prop. U′）`[PROVED]`。一般の同値（P1-eq）は `[CONJECTURE]`。
- 文レベル障害の補題（補題 S）`[PROVED]`、CONG との三分法（07）。
- A5′（`L ∈ RS ⇔ ω < ∞`）は未解決のまま。補題 N1 も未証明のまま。シフトグラフ型の反例探索は未着手 `[FAILED ROUTE ではなく未着手]`。

## 2. 決定可能性・計算量

- 有界の等式成分の有限和：定理 E1・U の条件は Presburger で書ける見込みだが、私有文字の仮定を外した一般形は未定式化。決定可能性は `[CONJECTURE]`。
- 一般の CFG 入力：RS 所属の決定可能性は未知。CFL の等価性の決定不能性から**直ちには結論しない**（正確な還元を構成していない）。Lemma F（07）により、RS の判定は少なくとも「素性枠の正規分離可能性」を含む。CFL どうしの正規分離可能性は一般に決定不能（Szymanski–Williams 1976 の古典的結果として知られるが、今回原典未確認 `[UNVERIFIED]`）。素性枠から RS 所属への還元の向きは「RS ⇒ 分離可能」の一方向だけなので、これも決定不能性の証明にはならない。

## 3. 逆向きの対応表

| もし | 何が言えるか | 何が言えないか |
|---|---|---|
| A5′ が真（`RS∩CFL ⇔ ω<∞`） | 衝突グラフの有界クリークという組合せ的条件で RS が判定される。類 (N)（`D_1`, if–then）と類 (S) はいずれも `ω=∞` で、A5-R 型も含めて「有限型で救えない ⇔ 任意に大きい混同族がある」 | 人間言語のどの構文が RS かは、構文の形式化（忠実な表現、06 R1）を別に与えないと決まらない。構成素で代入する学習者には無関係（07 §3） |
| A5′ が偽 | 有限クリークしかないのに有限型で救えない、新しい種類の衝突（シフトグラフ型など）が分類原理になる | それが自然言語の構文に対応する証拠は今のところない（例が A5-R 型の人工的な計数比しかない） |
| P1-eq（等式成分の和）が真 | 「核の整合性」が、構文の重ね合わせが安全な条件の正確な答えになる | 自然言語は計数比を課さないので、言語学上の適用例がない |
| 所属が決定不能 | 実際の文法に対しては、有界・可視・一回転などの部分クラスでの判定に限られる | 一般の文法理論の比較基準にはならない |

## 4. 「RS∩CFL の特徴付けはなぜ言語学的に重要か」

今回の結果からは、**重要性を支える答えは得られなかった**。特徴付けが与えるのは「有限型の**全因子**代入が安全か」の完全な判定であり、自然言語の動機を持つ障害（入れ子＋姉妹、if–then）は構成素の代入には現れない（07 Theorem C-sep）。構成素に現れる障害（類 S）の例は、文法として自然な実在例を欠く。したがって特徴付けの価値は**形式言語・文法推論の内部**（TCS #1 の open problem、分布学習のクラス境界）にとどまると判定する。


---

<!-- source: 09_PREREG.md -->

# 09 事前登録（実験コードの作成・実行の前に commit）

日時：2026-12-05（JST）。この文書は `code/exp_substitution.py` を書く前に local commit する（push は不可、00 参照）。以後の変更は末尾の変更記録に理由とともに追記する。

## 対象と位置づけ

**合成言語のみ**。人間の判断・コーパスは使わない（このセッションで人間参加者を募集しない。人間実験には倫理審査と同意が必要）。この実験は 05・07 の定理が**有限標本でどう見えるか**の確認であり、形式定理の反証実験ではない。「学習者が人間の認知モデルである」根拠は与えない。

## 言語対（04 で固定した最小対。RS 側 / 非 RS 側）

| 対 | RS 側 | 非 RS 側 | 統制されている性質 |
|---|---|---|---|
| P1 解消の義務性 | `nest = {u φ(u)^R}` | `nest_opt = {s u φ(u)^R}` | 同じ字母 {a,b,A,B}、両方 線形・決定性・一回転・VPL |
| P2 入れ子 vs 交差（中心標識つき） | `{u c u^R}` | `{u c u}` | 同じ字母、両方 一意的に解析可能。非 RS 側は CFL でない（統制できない点として記録） |
| P3 重ね合わせ | `{aⁿbⁿ}` | `{aⁿbⁿ} ∪ {aⁿb²ⁿ}` | 同じ字母、両方 線形。非 RS 側は非決定性（統制できない点） |
| P4 姉妹の入れ子 | `Δ* = (aⁿbⁿ)*` | `D_1` | 同じ字母、両方 決定性・非線形・VPL |

## 学習器（全て「一段の代入閉包」）

標本 `S`（有限、`S ⊆ L`）。`S` に現れる非空因子 `x, y` が `S` 内で文脈を共有し、かつ許可条件を満たすとき、`S` の文 `uxv` から `uyv` を生成する（両向き）。生成語のうち長さ ≤ `N_test` のものを集め、`S` に含まれないものを新規生成とする。

- **T0** 許可条件なし（Clark–Eyraud の弱代入）。
- **TS** 事前固定の形の typing が等しいこと。typing は次で固定：P1 は opener/closer の形（04 の `nest_shape`）、P2 は `c` の個数（0,1,≥2）、P3・P4 は `shape("ab")`（先頭・末尾・文字集合）。**テストで typing を最適化しない。**
- **TC** 構成素限定（O3、正解を与える）：`x, y` がともに `L` の文（完全な語）であるときだけ代入する（文は全ての対で文法の開始記号の収量）。
- **BG** 対照：bigram（境界記号つき）閉包。長さ ≤ `N_test` の語で全ての bigram が `S` に現れるもの。

## 標本

- 主条件：`S = L ∩ Σ^{≤N_train}`（網羅）。`N_train ∈ {6, 8, 10}`、`N_test = N_train + 2`。
- 副条件：主条件の各 `S` から seed `20261205` で 50% を無作為抽出。

## 主要指標

過剰生成率 `OG = |G \ L| / max(1, |G|)`（`G` = 新規生成）と、`|G \ L|` の絶対数。過小生成は一段閉包では測らない。

## 事前の予測と失敗基準

- **PR1（定理から保証される）**：TS の過剰生成は RS 側で全条件 0。`OG > 0` が一つでも出たら、05 の定理か typing の実装が誤り。
- **PR2**：非 RS 側では、TS の過剰生成が `N_train = 10` の主条件で `> 0`。失敗基準：主条件の全ての `N_train` で 0 なら、「RS の障害は小さい有限標本では現れない」と記録し、有限データでの関連性を弱める。
- **PR3（構成素対照、07 命題 C の確認）**：TC の過剰生成は P4 の非 RS 側（`D_1`）で 0、P1・P3 の非 RS 側（文レベル障害）で `> 0`。失敗基準：`D_1` で TC が `> 0` なら 07 命題 C は誤り。P1・P3 で TC が 0 なら「文レベル障害」の解釈は有限標本では見えない。
- **PR4（対照）**：BG は全ての対の両側で過剰生成する（RS 側と非 RS 側を区別しない）。区別するなら記録する。

## 識別力についての事前の注意

PR1 は定理の帰結で、データから新しいことは分からない。PR2–PR4 も合成言語の上での帰結であり、**人間の言語についての識別予測ではない**。人間についての識別予測は 11 で検討し、実施は計画のみ。

## 変更記録

1. 2026-12-05：P1 の `N_train = 10` を両側とも削除（計算時間：非 RS 側は文 3969 個で T0 が 10 分を超えた。`N_train=8` で 5.9 秒）。P2–P4 は `{6,8,10}` のまま。**開示**：この判断のための時間計測で、T0 の生成数・過剰生成数（全対・`N_train ≤ 8`、および P2–P4 の 10）を見た。TS・TC・BG の結果は見ていない。PR2 の判定は P1 では `N_train = 8` で行う。
2. 2026-12-05（結果確認後、復元テストで発見）：出力に表示する**例の語の選び方**が Python の集合の順序に依存し、再実行で変わることが分かった。例の選択と証明書の文脈の選択を（長さ, 文字列）順に固定した。**生成数・過剰生成数は再実行の前後で全て一致**（統計量は変わらない）。


---

<!-- source: 10_EXPERIMENT_RESULTS.md -->

# 10 実験結果 `[EXPERIMENT ONLY]`

事前登録：09（実験コード作成前に local commit `a0dc0a1`、変更 1 件を結果確認前に `2402ee4`）。コード `code/exp_substitution.py`、出力 `code/exp_substitution_output.txt` / `.json`。合成言語のみ。実行時間 20 秒。

## 1. 主条件（網羅標本）の要約：過剰生成の語数 `|G \ L|`

| 対 | 側 | N | T0 | TS | TC | BG |
|---|---|---|---:|---:|---:|---:|
| P1 解消 | RS `nest` | 8 | 248 | **0** | 0 | 8132 |
| | 非 RS `nest_opt` | 8 | 89976 | **8658** | **26570** | 6272 |
| P2 入れ子/交差 | RS 標識つき鏡像 | 10 | 0 | **0** | 0 | 293802 |
| | 非 RS 標識つきコピー | 10 | 260 | **260** | **200** | 293802 |
| P3 重ね合わせ | RS `{aⁿbⁿ}` | 10 | 20 | **0** | 0 | 60 |
| | 非 RS `∪{aⁿb²ⁿ}` | 10 | 264 | **34** | **27** | 56 |
| P4 姉妹 | RS `Δ*` | 10 | 478 | **0** | 111 | 1984 |
| | 非 RS `D_1` | 10 | 474 | **0** | **0** | 1851 |

（N=6, 8 の全行と 50% 副標本は出力ファイル。傾向は同じ。副標本では標本が 1–3 語になる P3 で生成自体がほぼない。）

## 2. 事前登録の予測の判定

- **PR1（RS 側で TS = 0）**：全条件で成立。定理（TCS #1 の健全性＋05 の typing）の帰結であり、新しい情報はない。
- **PR2（非 RS 側で TS > 0）**：P1・P2・P3 で成立。**P4 で不成立**（`D_1` で全条件 0）。原因：事前登録した P4 の typing `shape("ab")` は `ba` を含む因子を全て死語の型にするため、障害族 `bⁱaⁱ` を代入しない。事前登録の失敗基準に従い「P4 では RS の障害は（この typing の学習者には）有限標本で現れない」と記録する。
  - **探索的追加（事前登録外、P4 の失敗を見た後）** `code/exp_p4_exploratory.py`：TCS #1 の typing `s⋆`（先頭・末尾・`ba` を含むか）では、`Δ*` で 0、`D_1` で N=8 から過剰生成（N=10 で 86 語、例 `abbaab`）。事前登録の結論は変えない。
  - **読み**：「閉じてから開く」因子（転回を含む因子）への代入を拒む学習者は、`D_1` の障害を完全に避ける。障害が非構成素にしかないこと（05 Prop. C）の有限標本での現れ。
- **PR3（構成素限定 TC）**：`D_1` で 0（成立）、P1・P3 の非 RS 側で > 0（成立）。P2 の非 RS 側（コピー、文レベル障害）でも > 0。
  - **予想外の観察**：`Δ*`（RS 側）で TC が過剰生成（N=10 で 111 語、例 `aababb`）。TC は「全ての文が一つの範疇」と仮定するが、`Δ*` の文は一ブロックの文と複数ブロックの文で分布が異なる（自然な文法は範疇 `S` と `T` を持つ）。**構成素限定の代入は、正しい範疇の数を知らないと RS の言語でも危険**。C-full の安全性は CONG（範疇が統語類に収まること）が条件であり、RS とは独立の条件であることの例。
- **PR4（bigram は区別しない）**：成立。全ての対の両側で大量に過剰生成。

## 3. 何が分かったか

1. 有限標本でも、05 の三分法 (R)/(N)/(S) の区別は代入学習者の誤りのパターンとして現れる：(N) の `D_1` は構成素限定・転回を避ける typing で誤りゼロ、(S) の `nest_opt`・コピー・重ね合わせは構成素限定でも誤る。
2. いずれも合成言語の上での定理の帰結の確認で、**人間の言語についての識別予測ではない**。
3. 失敗した予測（PR2 の P4）は、事前登録の typing の選択に依存していた。障害の有無が「どの因子に代入を許すか」という学習者の設計に強く依存することを示す。


---

<!-- source: 11_EMPIRICAL_PREDICTIONS.md -->

# 11 経験的予測（設計のみ。人間データ・コーパスは未取得）

## 1. 四文証明書による有限データの扱い（§8.1）

- 衝突一つは自明 typing の反証、`k` クリークは `μ ≥ k`。有限クリークは RS 外の証明ではない。今回の証明書は全て**合成文法の厳密な所属判定**に基づく（`code/`）。
- 実在言語の負例（文法書の非文・母語話者判断）は**取得していない** `[UNAVAILABLE]`。母語話者判断を生成していない。
- 実在の例と生成器の例を分けるファイル構成は、実データがないため空。

## 2. 識別予測の候補と判定

| 予測 | 内容 | 既存理論の予測 | 識別力 | 判定 |
|---|---|---|---|---|
| P1（依頼文） | 同じ下位クラス・同じ埋め込み深さの対で、固定有限 `s` の代入器は RS 側で安全、非 RS 側で衝突誤り | n-gram・有界スタックも非 RS 側で誤る；構成素限定モデルは M3 で誤らない | 合成言語の上でのみ（10）。人間について：**ない**。最小対 M1–M3 の非 RS 側の構造（深さ 3 以上の姉妹埋め込み、開いたままの依存）は人間の処理で既に困難で、誤りの原因を RS に帰属できない | 設計のみ。実施価値は低い |
| P2 | 形態的な極性の手がかり（開き／閉じ）の有無で、依存長を一定にして型付き代入の汎化が変わる | DLT・surprisal は手がかりで処理が易しくなると予測（同じ方向） | 弱い：方向が同じで、RS 固有の量的予測がない。hierarchical round の P2 の予測と同じ | 棄却（識別力なし） |
| P3 | 単独の構文と、因子を共有する別構文の混合学習で、新しい衝突が代入を危険にする | 曖昧性・複雑性の増加でも同じ方向 | 合成言語でのみ。自然な重ね合わせの例（核の不整合）が見つからない（04 H_B） | 合成実験に限定、未実施 |
| P4 | 構成素境界と衝突の密な領域の関係 | 構成素代入理論（CONG）は (N) 型の障害を予測しない | **否定的な結果が出た**：自然言語の動機を持つ (N) 型の障害は非構成素にしかない（05 Prop. C）。人間が構成素で代入するなら、RS は人間の汎化について何も予測しない | 反証条件（RS が非構成素の障害しか捉えない）が**成立**した |
| 追加 | 解消の任意性（M1）と中間 VP 欠落の錯覚（Gibson–Thomas 1999、Vasishth et al. 2010） | 処理理論（記憶の減衰・予測の保持）が既に説明。英独差は動詞末尾の頻度で説明されている | なし：錯覚は文法の所属ではなく受容性。RS の側から独立の予測が出ない | 棄却 |

## 3. 反証条件（言語学的仮説について）

検討した言語学的仮説 H_RS：「人間の分布的汎化は、有限型の全因子代入で近似でき、その安全性の限界（RS）が人間言語の構文の分布を制約する」。

- 否定される観測：(a) 人間が非構成素の文字列に対して分布的な汎化を行わない（構成素でのみ代入する）証拠。既存の構成素テストの方法論と Clark–Eyraud 2007 の過剰生成の記述（§7.3）は、すでにこの方向を示唆する。(b) 類 (N) の構文（姉妹つき中央埋め込み・if–then の入れ子）が、深さ以外を統制して類 (R) の構文と同程度に獲得される証拠。
- 今回の判断：H_RS には**独立の根拠がない**（07 §3）。形式定理は人間の実験で反証されないが、H_RS は経験的な支持を欠く。

## 4. 倫理

人間参加者を使う実験は倫理審査と同意が必要。このセッションでは募集・実施していない。


---

<!-- source: 12_ADVERSARIAL_AUDIT.md -->

# 12 厳しい査読（自己査読。独立査読ではない）

同じ agent による自己査読である。独立査読は行っていない。

## 依頼文 §10 の 12 項目への回答

| # | 指摘 | 回答 |
|---|---|---|
| 1 | 有限コーパスは全て RS | 有限データの RS 所属を根拠にした主張はない。実データは使っていない（11）。 |
| 2 | 「人間は学べない」へのすり替え | していない。RS 外でも代入を控えれば過剰生成は避けられる（07 §4、10 の P4）。RS 内でも未知 `s` の一様同定は不可能 `[KNOWN]`。 |
| 3 | 構造的な素性伝播を無料で与えていないか | 05 の typing は全て有限半群射として明示（形 typing、`τ`、`c` の個数、`ζ_3`）。O3 は 07 の対照だけ。巨大な統語射を人間の知識と見なしていない（A4′ の `|Synt⁺|` は上界としてのみ）。 |
| 4 | 全因子の衝突と構成素代入の失敗の混同 | 07 §3 で C-occ／C-full を分け、主要な結論（Theorem C-sep）がまさにこの区別。 |
| 5 | 部分集合から全体への移送 | 正規切片と逆像の対偶だけを使用（06 §1）。準同型像・正規切片の RS 所属からは何も結論していない（06 R2, R3）。自然言語全体について「∉ RS」とは主張していない。 |
| 6 | 語彙の潰し・正解の括弧で結果を作っていないか | 06 R1（忠実な語彙化で不変）と R2（潰すと両方向に変わる）を両方示した。04 の 1b/1d はこの差を明示。 |
| 7 | 既存の分類軸で同じ区別ができないか | M1–M3 は線形・DCFL・一カウンタ・VPL・一回転を両側でそろえた（05 §6）。ただし **CONG（Clark 2010）と RS の差**は既知の軸であり、07 の三分法は既知の包含 `RS∩CFL ⊆ CONG` による分割で、新しい軸ではない。処理負荷（深さ・依存距離）との差は人間について示せていない。 |
| 8 | A4′・A5-R・A5′ の監査 | 01 §3：A4′ の深さを確定（木の高さでは下界 `k−2`）、A5-R の旧証明の穴（成分をまたぐ `(ε,ε)` 共有）を発見し修復、A5′ は予想のまま。未証明の補題（N1、予想 F′、P1-eq）は証明に使っていない。 |
| 9 | μ・ω・χ・記述量・処理資源の混同 | μ は `|im s|` のみ。A4′ の `|Synt⁺|` は μ の上界であって等号ではない。処理資源とは結び付けていない。 |
| 10 | 意味・依存対応を弱生成能力で扱っていないか | 04 の系列 7（wh–空所）・8（束縛）は扱わないと明記。交差依存は計数切片と語彙的照合を区別したが、依存対応の正しさ（強生成能力）は扱っていない。 |
| 11 | 文法性と頻度・処理の差、事前登録 | 中間 VP 欠落の錯覚は受容性であって文法ではないとして予測から外した（11）。事前登録の失敗（PR2 の P4）をそのまま記録し、探索的追加を区別した（10）。事前登録の変更 1 件は結果を見る前に理由とともに記録（09）。ただし時間計測で T0 の結果を見ていたことを開示。 |
| 12 | 既存結果の直接の系を新定理として数えていないか | 次節の表で区別。R1・R3 の否定方向・Lemma S・Lemma F は初等的または既知の閉包の系で、新規性の点数に入れない。 |

## 定理ごとの監査

| 結果 | 依拠する先行定理 | 反例の所属・射の準同型性の確認 | 自己評価 |
|---|---|---|---|
| 05 定理 E1 | なし（直接証明） | 形 typing の合成則を証明内で確認。bounded：`aⁿbⁿ`, `aⁿbⁿcⁿ`, `aⁿbᵐcⁿdᵐ`, L1, L2 で違反なし | 正しいと考える。初等的。**先行例の有無は未調査**（有界言語の代入可能性の文献は検索していない） |
| 05 補題 S | TCS #1 Lemma finite-monoid-obstruction、CONG の定義 | Cor. S.1 の各分離文脈は手計算と bounded で確認（偶数回文の分離文脈は執筆中に誤りを見つけ `(ab^{2k}a, ε)` に訂正） | 正しい。初等的 |
| 05 Prop. N | なし | `τ` の合成則（`C·O = 0`）は明らか。trivial typing の反例を機械確認 | 正しいと考える |
| 05 Prop. M | Prop. N の議論 | bounded：自明 typing で違反なし（|x|≤5、文脈 ≤8） | 正しいと考える |
| 05 Prop. C | 決定性プッシュダウンの標準的な議論 | bounded：長さ ≤9 の全ての文が `p` と同じ分布 | 正しい |
| 05 定理 U | 有限半群の index/period | A5-R で仮定を確認 | 正しいと考える。私有文字の仮定は強く、一般性は限定的 |
| 05 Prop. U′ | なし | bounded で違反なし | 正しい |
| 06 R1 | TCS #1 Prop. finite-info-closure (iii) | — | 既知の閉包の系 |
| 06 R2 | 05 | 像の一致を長さ ≤ 8 で確認 | 正しい |
| 07 Lemma F | なし | — | 初等的 |
| 07 Theorem C-sep | 05 Prop. C、TCS #1 §9.4 | — | 既知の CONG/RS の差の具体化 |

## 最も弱い点

1. 自然言語との対応は全て人工モデルで、一次文法資料を読んでいない。系列 2（主要部中央の名詞句）と 3b（語彙的交差）は、実在言語の記述次第で類 (S) の実例になり得るが、今回確かめていない。
2. 構成素で代入する学習者を「人間のモデル」とする根拠も、全因子で代入する学習者を人間のモデルとする根拠と同様にない。Theorem C-sep は「RS が人間について何かを言う」ことへの反証ではあるが、「構成素代入が人間を説明する」ことの証明ではない。
3. 先行研究の検索は狭い。等式成分の結果（E1）や三分法の例の多くは、文法推論の文献に既に現れている可能性がある。


---

<!-- source: 13_CANDIDATE_COMPARISON.md -->

# 13 旗艦候補の比較

採点：根本的な問い 30／言語現象の説明力・識別性 25／数学の深さ・一般性 20／新規性 15／実現可能性・再現性 10。(i) 今回の実績、(ii) 次の旗艦定理と経験的検証が成功した場合の価値、(iii) 次ラウンドへの投資の妥当性。点数は確率ではない。

| 候補 | 具体命題（今回） | (i) | (ii) | (iii) | 最も強い反証 | 次の急所 |
|---|---|---:|---:|---:|---|---|
| A 文脈自由言語内の新しい言語学的境界 | M1–M3（古典的下位クラスを統制した RS 対） | 38 | 50 | 20 | 境界が示す区別（姉妹つき入れ子）は非構成素の障害にしか現れない（07 C-sep）；もう一方（解消の任意性）は自然な実例がない | 類 (S) の自然な実例 |
| B 表現と移送 | 06 R1（忠実な語彙化で RS と μ が不変）、R2（情報を失う抽象化で両方向に不安定）、R3 | 30 | 40 | 12 | R1 は既知の閉包の系。移送は Chomsky/Shieber 型の論証の逆像版で、新しい経験的内容がない | — |
| C 有限素性 vs 無界の構造情報 | 観察 7.1（素性の数は無関係）、Lemma F（正規分離が必要）、三分法 (R)/(N)/(S) | 42 | 55 | 28 | 三分法は既知の `RS∩CFL ⊆ CONG` による分割。素性枠の非分離性（予想 F′）は未証明で、実在言語での確認もない | 予想 F′ の証明と、主要部中央型の名詞句で数が主要部だけに標示される言語の一次資料 |
| D 言語学的帰結を持つ RS∩CFL の特徴付け | E1、U、U′、補題 S、A5-R の修復 | 40（数学として）| 55（数学として）／言語学への帰結は 08 §4 のとおりなし | 25 | 特徴付けが言語学上の区別に必要だという接続が示せなかった | P1-eq の証明（私有文字なし） |
| E 反証可能な分布的汎化の理論 | 事前登録した合成実験（PR1, PR3, PR4 成立、PR2 は P4 で不成立） | 15 | 30 | 5 | 人間についての識別予測が一つも残らなかった（11） | — |

**総合**：(i) **40**、(ii) **52**、(iii) **20**。

根拠と減点：
- 根本的な問い（30）：12/30。「RS が人間言語の区別を捉えるか」に対し、反証可能な形で否定的な答え（入れ子の障害は非構成素だけ）を得た点は貢献だが、肯定的な発見はない。
- 説明力・識別性（25）：6/25。統制した最小対は作れたが、人間についての識別予測なし。
- 数学（20）：11/20。E1・U・S・N・M は正しいと考えるが初等的〜中程度。A5′ 未解決。
- 新規性（15）：6/15。CONG との関係・閉包は既知。等式成分・核の不整合・標識つき鏡像／コピーの対比は新しい可能性があるが文献確認が狭い。
- 実現可能性・再現性（10）：5/10。コードとテストは再実行可能（32/32、実験 20 秒）。push は不可（bundle で代替）。

信頼度：中。最大の不確実性は先行研究の網羅性と、類 (S) の自然な実例が一次資料で見つかるかどうか。

参考（同一条件ではない）：旧 strategy review D 71、階層的 observer E 72、POS 51/70/58、語順 44/68/35、交換法則 20/40/10、意味論的普遍性 45/63/40。

## TCS #1 との二軸比較

| 軸 | TCS #1（原稿の実際の主定理） | 今回 |
|---|---|---|
| 形式言語研究としての価値 | 固定 `s` の再構成、BUNF typed thickness による特徴データの多項式上界と指数分離、窓–群の場合の多項式 thick data、線形の場合の多項式特徴データ。完成した論文（TCS で major revision 後の R1 投稿済み）。定性的部分は Yoshinaka 2015 の特殊化と自認 | 命題の集まり（E1, U, U′, S, N, M, C）。TCS #1 の open problem に部分的に答えるが、A5′ は未解決。**TCS #1 より明確に低い** |
| 言語学上の価値 | 原稿は言語学的主張をほぼしない | 否定的結果（入れ子の障害は構成素に現れない）が主。肯定的な言語学的価値は TCS #1 と同程度に低い |


---

<!-- source: 14_FINAL_VERDICT.md -->

# 14 最終判定

**判定：NO-GO（言語学的旗艦としては凍結）。点数 (i) 40 / (ii) 52 / (iii) 20。** 数学的な問題（RS∩CFL の特徴付け、P1-eq、A5′）は TCS 側の研究課題として残し、廃棄しない。

## 最後の問いへの答え

> 「RS∩CFL の特徴付けによって、これまでの形式言語理論・文法推論・統語論では捉えられなかった、人間言語のどの区別を初めて数学的に説明できるのか？」

**今回の調査では、そのような区別は見つからなかった。** 特徴付けが判定するのは「有限型の**全因子**代入が安全か」であり、自然言語の動機を持つ障害（if–then の入れ子、姉妹つき中央埋め込み）は、すべて構成素でない部分文字列（「i 個閉じて i 個開く」因子）から生じ、構成素どうしの代入には現れない（07 Theorem C-sep）。構成素レベルに現れる障害（開いた依存を残して文を終える、語彙的な交差、計数比の異なる二構文の重ね合わせ）には、文法的に実在する自然な例を今回確認できなかった。

## 一段落の回答：RS∩CFL の特徴付けはなぜ言語学的に重要か

今回の結果では、言語学的に重要だと言える根拠は得られなかった。特徴付けは、Clark–Eyraud 型の「任意の部分文字列を代入する」学習則が有限の素性で安全になる言語の正確な境界を与え、その境界は線形性・決定性・可視性・一カウンタ性のどれとも一致しない（最小対 M1–M3）。しかし言語学の代入テストは歴史的に構成素を発見するために任意の列へ適用されてきたもので、一般化は構成素に対して行われる。構成素に限ると、入れ子による障害は消え、残る障害は自然な文法に例を持たない構造に対応する。したがって特徴付けの価値は、分布学習のクラス境界という数理理論の内部に限られる、と判定する。

## 判定の根拠（GO 条件に照らして）

- T2（言語学的橋渡し）：独立に定義した構成素を対象にすると、RS の差は入れ子の場合に消える（否定的な T2）。肯定的な T2 はない。
- T1（数学）：等式成分の定理 E1、核の不整合の障害（定理 U）、文レベル障害の補題 S、一回転の可視入れ子（Prop. N）、標識つき鏡像／コピー（Prop. M）は証明したが、A5′ の一般形は未解決。
- T3（識別予測）：人間について識別力のある予測は残らなかった（11）。
- NO-GO 条件のうち「RS が非構成素の人工的な障害に主に依存する」と「言語学への接続が示せない」に該当。「自然な表現で分類が不安定」には**該当しない**（忠実な語彙化では不変、06 R1）。

## 今回の主要な結果（位置）

| 結果 | ラベル | 位置 |
|---|---|---|
| `{aⁿbⁿ}` は Clark–Eyraud 代入可能でない（過去記録の訂正） | `[KNOWN]`（Clark–Eyraud 2007 §6.1）＋`[CORRECTION]` | 01 §3 |
| A5-R の旧証明の穴（成分をまたぐ `(ε,ε)` 共有）と修復 | `[CORRECTION]`＋`[PROVED IN THIS RUN]` | 01、05 §5 |
| A4′ の深さの確定（未完の if の数）、`k ≤ μ ≤ |Synt⁺|`（k≤6 で 14〜504） | `[PROVED]`／`[EXPERIMENT ONLY]` | 01 |
| 定理 E1：等式成分は一定サイズの形 typing で RS（非 CF も含む） | `[PROVED IN THIS RUN]` | 05 §1 |
| 補題 S と Cor. S.1：文レベルの障害 | `[PROVED IN THIS RUN]`（初等的） | 05 §2 |
| Prop. N：一回転の可視入れ子は素性の数によらず 4 型で RS | `[PROVED IN THIS RUN]` | 05 §3 |
| Prop. M：標識つき鏡像は自明 typing で代入可能、標識つきコピーは RS 外 | `[PROVED IN THIS RUN]` | 05 §3 |
| Prop. C／Theorem C-sep：if–then と Dyck の障害は非構成素だけ | `[PROVED IN THIS RUN]`（`D_1` は `[KNOWN]`） | 05 §4、07 §3 |
| 定理 U：核の不整合による重ね合わせの障害；Prop. U′ | `[PROVED IN THIS RUN]` | 05 §5 |
| 06 R1–R4：忠実な語彙化で不変、情報を失う抽象化で両方向に不安定 | R1 は既知の系、R2 は `[COUNTEREXAMPLE]` | 06 |
| Lemma F：素性枠には正規分離が必要 | `[PROVED IN THIS RUN]`（初等的） | 07 §2 |
| 予想 F′、P1-eq、A5′ | `[CONJECTURE]` | 07、05、08 |

## 実構文族の比較表（要約。全体は 04）

| 構文族（モデル） | RS | 観測レベル | 必要な追加情報 | 既存理論との差 |
|---|---|---|---|---|
| 一致＋一回転の中央埋め込み | ∈（4 型） | O0 | 開き／閉じの区別だけ（素性は不要） | VPL と同じ側。POS で開閉を潰すと ∉ |
| 一致＋姉妹つき中央埋め込み | ∉（非構成素） | O0 | 高さ（無限 observer）または構成素 | CONG では安全。DCFL・VPL では区別できない差 |
| if–then（then 義務／任意） | ∉（非構成素） | O0 | 同上 | 同上 |
| 交差依存：計数切片／語彙的照合 | ∈ ／ ∉（文レベル） | O0 | — | チョムスキー階層と逆向きの分類になる場合がある |
| respectively（計数） | ∈ | O0 | — | — |
| 解消の任意性 | ∉（文レベル） | O0 | 無限個の範疇 | 自然な文法の実例なし |
| 主要部中央の名詞句の数 | UNKNOWN（予想 ∉） | O0 | 正規分離不能なら救えない | 素性統語論との接点。未検証 |

## 保存・検証の実測

- **push：0 回（権限が得られなかった）。** remote の branch は作成していない。
- `origin/main`：`04b687c40cabd6afaed7520426af65a8aa0ff37d`（開始時に実測）。
- local branch HEAD、bundle の検証、別 clone での復元、コードの再実行：15 の末尾と統合版の末尾に記録。


---

<!-- source: 15_NEXT_PROMPT_OR_FREEZE.md -->

# 15 凍結と再開条件

**判定：凍結（言語学的旗艦として）。** 勝算がないまま次ラウンドは提案しない。

## 再開条件（いずれか一つが満たされた場合のみ）

1. **構成素レベルの障害の自然な実例**：一次文法資料（文法書・記述論文）で、類 (S) の構造が文法的に実在する言語が確認されること。最有力の候補は予想 F′（主要部中央の名詞句で、数・性などの素性が主要部の名詞にだけ標示され、両側の修飾が再帰的）。予想 F′ の証明と、その素性体系を持つ言語の記述の**両方**が要る。
2. **人間が非構成素の列に分布的汎化を行う独立の証拠**：構成素でない列への代入的な一般化を示す実験・獲得データ。これがあれば、RS（全因子版）が人間の汎化のモデルになる根拠が生じ、類 (N)（入れ子＋姉妹、if–then）について検証可能な予測が立つ。
3. **A5′ または P1-eq が、自然言語の構文に独立に対応する新しい衝突の型を生む形で解決**されること（例：有限クリークしかないのに有限型で救えない衝突が、実在の構文の形式化に現れる）。

## 数学の課題として残すもの（凍結・廃棄とは別）

- P1-eq（等式成分の有限和で `RS ⇔ ω<∞`、私有文字の仮定なし）。08 §1。
- A5′ の一般形と、シフトグラフ型の衝突の CFL での実現。
- `L_if^{(k)}` の μ の正確な値（下界 `k`、上界 `|Synt⁺| = Θ(k³)` 程度）。
- 06 R4 の逆（符号で RS が保たれるか）。

これらは TCS #1 の open problem の系列として、TCS 側の研究枠で扱う方が適切（言語学的旗艦の評価軸では投資の妥当性が低い）。


---

<!-- source: code/README.md -->

# code — Project #2 RS linguistic significance, Round 1

Python 3 (standard library only). Run each script with `python3 -I` from this directory.

| file | purpose | command | output | runtime |
|---|---|---|---|---|
| `rs_lib.py` | membership oracles (direct + CFG parser), bounded distributions, four-sentence certificates, typing-violation search, shape typings | (library) | — | — |
| `check_audit_and_pairs.py` | 32 bounded checks for 01/04/05 (audit of A4/A4′/A5-R, minimal pairs, typings) | `python3 -I check_audit_and_pairs.py` | `check_audit_and_pairs_output.txt` | ≈ 1 min |
| `check_extra.py` | trivial-typing certificate for `nest`, trivial typing for marked mirror | `python3 -I check_extra.py` | `check_extra_output.txt` | seconds |
| `exp_substitution.py` | preregistered experiment (09) | `python3 -I exp_substitution.py > exp_substitution_output.txt` | `exp_substitution_output.txt`, `exp_substitution_output.json` | ≈ 20 s |
| `exp_p4_exploratory.py` | exploratory (not preregistered) P4 with TCS #1 typing `s⋆` | `python3 -I exp_p4_exploratory.py` | `exp_p4_exploratory_output.txt` | seconds |

All checks are bounded: they can refute a typing with a certificate, never prove safety for an infinite language. Proofs are in `../05_SEPARATION_THEOREMS.md`.

Seed for the random half-samples: `20261205` (single `random.Random` stream consumed in loop order).
