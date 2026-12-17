# 論文11 §4 改訂案の吟味 — 補題4.1・定理4.2(2026-12-12)

対象は英語版の `typing-lower-en.tex` です。改訂版はこのファイルの差し替えで、ほかに `typing-examples-en.tex` の1文と、`main.tex` の文献1件を変更します。日本語版はまだ同期していません。

## 結論

- **数学の内容は変えていません。** 補題4.1の (ii) は現行の主張と同値な言い換えです。定理4.2は、主張の O(n)・Ω(2^n) を、証明中にすでにあった具体的な値(と Lean で確認済みの値)に置き換えました。
- 現行稿に**誤りは見つかりませんでした**。問題は、定義の欠落・場合分けの圧縮・一文での飛躍など、読者が自力で埋める必要がある箇所でした。これらは、Step 1–7(補題)と Claim 1–6(定理)に分けて明示しました。
- 証明の構成は Lean の証明(`LowerSourceParser` と `Lower*` 一式)と一対一に対応させました。原始性の証明は、Fine–Wilf を使う議論から、Lean と同じ「接頭辞2つの比較と消去」に置き換えています。
- 分量:補題は 668 語から 1206 語、定理は 1147 語から 1610 語になりました。英語版のページ数は 25 から 27 に増えます。ビルドで警告は出ていません。

## 現行稿の問題点と対処

### 補題4.1

| # | 箇所 | 問題 | 種類 | 改訂案での対処 |
|---|---|---|---|---|
| 1 | frame 不変量 | 「top of level j」が、マーカーが先頭にあるときに何を指すか定まらない。不変量が集合として定義されていない | 定義の欠落 | フレームの列の集合 𝓕_j を定義し、well-formed スタック 𝒮 = ⋃(𝓕_j ∪ X_j𝓕_j) とした(Step 2) |
| 2 | 同上 | 遷移で閉じていることの証明が「An opening … installs a frame」の一文だけ | 飛躍 | 遷移を4種類に分け、それぞれ閉包性を示した。「X_j が先頭でなければ直後は b̄_{j+1}」という構造的事実を明示した |
| 3 | 単射性 | 逆写像の「lowest remaining marker subscript の一つ下」が、先頭がタスク記号のときに読みにくい | 曖昧 | ポップ後のスタック F' の先頭記号からレベルを決める形にした(Step 3) |
| 4 | first passage | 用語が定義されていない。「W_i に一致する」の証明が帰納の一言だけ | 定義の欠落・飛躍 | (P0)(P1)(P2) の三分法として述べ、帰納法で証明した(Step 5)。Lean の `Progress` に相当する |
| 5 | 定義域の主張 | ポップのケース(「the binary marker cannot read …」)が圧縮されている | 飛躍 | Step 4 で、露出したタスクの直後が b̄_i であることから矛盾を導いた |
| 6 | 共通の終点 | 3つの場合が1文に詰め込まれている。最初の文字が異なりうるのが b と c だけである理由が書かれていない | 圧縮 | Step 6 で箇条書きにし、遷移表から b と c に限られることを明記した |
| 7 | 帰納の範囲 | reachable 上の主張を帰納の途中で保てる理由が書かれていない | 飛躍 | 𝒮(reachable を含む)上で帰納し、最後に reachable に制限した(Lean と同じ) |
| 8 | (ii) | 「どちらかが空か単一文字のべきなら x=y」という片側の主張のみ | 表現 | 「x=y、または両方とも varied」という二分法にした。同値で、定理4.2で使いやすい |

### 定理4.2

| # | 箇所 | 問題 | 種類 | 改訂案での対処 |
|---|---|---|---|---|
| 9 | 原始性 | Fine–Wilf の特殊ケースと gcd を使う論法が長い | 読みにくさ | w₁R と Rw₁ が同じ長さの接頭辞であることから可換性を出し、消去で矛盾にした(Claim 1、Lean の `commute_of_long_overlap`)。FineWilf1965 は引用されなくなるので文献リストから削除 |
| 10 | A ≠ B | 「nontrivial rotation is different」の根拠がない | 欠落 | Lothaire 1.3.2(既に引用済み)からの1行の証明を加えた |
| 11 | 同期 | 少なくとも d 文字重なる designated block の存在を、長さの比較だけで済ませている | 飛躍 | j = ⌊p/κ⌋ でブロックを具体的に指定し、2rd = κ+2d を明示した。|δ| ≤ rd−d と、B を A として読んでしまうことの根拠も書いた(Claim 3) |
| 12 | 識別 | 「containing its token」が長さの条件として書かれていない | 曖昧 | 接頭辞は長さ κ₀ 以上、接尾辞は長さ κ−κ₀ 以上という条件にした(Claim 2、Lean の `prefix_recovers_token` と一致) |
| 13 | トークン列の不変性 | 「a token in a whole codeword is known」は、因子の端にあるトークンについて不正確 | 不正確な一文 | 各トークンが「最初ではない」か「最後ではない」かで場合分けした(Claim 4、Lean と同じ) |
| 14 | 交換の境界 | 3つの語(uxv, uyv, u'xv')の役割が文章の中で混線しやすい | 読みにくさ | Claim 6 として独立させ、断片を f/g の記法で表し、2つのケースを明記した |
| 15 | 同上 | 「two cuts cannot lie in the same codeword」が、どの語について成り立つのか不明 | 曖昧 | 3つの語それぞれで、間に2トークンあることを根拠にした |
| 16 | フィルタ | 補題3.5を適用する前提の L_n ∈ 𝒞 の確認が暗黙 | 欠落 | 「有限かつ ∼_s-代替可能」と明記した |
| 17 | 文法 | 主張が O(n) だけ | 精度 | 規則数 5n−1、サイズ (5n−1)(2κ+3) ≤ (5n+1)(2κ+3)、太さ (2n+1)κ を明記した(Lean の `grammar_bounds` と一致) |
| 18 | 用語 | designated occurrence と付録Aの表現が揃っていない | 統一 | designated block に統一し、付録Aの1文を合わせた |

## 検証

### Lean との対応

| 改訂案 | Lean(`P11/`) |
|---|---|
| Step 1 重み | `LowerSourceParser.next_weight`, `run_weight_strict` |
| Step 2 well-formed | `Frames`, `Shape`, `next_shape`, `reachable_shape` |
| Step 3 単射性 | `undo`, `undo_next`, `run_injective_on_shape` |
| Step 4 タスク語 | `Word.pop`, `Word.domain_on_shape`, `Word.action_on_shape` |
| Step 5 first passage | `Progress`, `task_progress`, `source_language` |
| Step 6 共通の終点 | `common_endpoints`, `different_first_cross`, `full_reduced_cross` |
| Step 7 文脈 | `sharing_context`, `substitution` |
| Claim 1 | `LowerCodeWords.commute_of_long_overlap`, `no_proper_power`, `long_blocks`, `phase_rigid` |
| Claim 2 | `LowerTokenRecovery.prefix_recovers_token`, `suffix_recovers_token`, `LowerCodeWords.code_injective` |
| Claim 3 | `LowerCodePositions.full_block_overlap`, `LowerMarkerSync.marker_start_unique`, `LowerEncodedMarkers.actual_marker_start` |
| Claim 4 | `LowerEncodedMarkers.equal_factor_start_residue`, `LowerTokenLists.token_trace_invariance` |
| Claim 5 | `LowerCodePositions.countBefore`, `cut_length`, `LowerTokenLists.prefix_tokens_agree`, `suffix_tokens_agree`, `equal_middle_tokens_force_source_equality` |
| Claim 6 | `LowerPhysicalCuts.glue`, `LowerPhysicalExchange.literal_replacement` |
| 代替可能性・フィルタ・文法 | `encodedLang_substitutable`, `LowerEvidenceWitness.grammar_bounds`, `char_forced`, `lock_forced`, `fixed_alphabet_lower_bound` |

### 有限検査(この改訂案のために新たに実施)

- **補題4.1(n = 0…4):** 次の各点を全数で検査し、すべて成立しました。
  - 𝒮 が遷移で閉じていること、各文字の作用が単射であること、重みが減少すること。
  - Step 4 の「定義域 ⇔ 先頭が X_i」。
  - Step 5 の帰結(n ≤ 2 では長さ12以下の全語について run(X_n) = λ ⇔ w ∈ W_n)。
  - Step 6(長さ5以下の全語対、ただし n = 4 では長さ4以下。𝒮 上)。
  - W_n の全因子について、文脈を共有すれば分布が等しいこと、および二分法 (ii)。

  n = 4 では |W_4| = 1806、因子は 141,334 個です。また n ≤ 4 では、reachable と well-formed が一致しました。
- **定理4.2:** 付録Aの具体例(s₂、A = aaab、B = baaa、κ = 64、κ₀ = 52)で検査しました。
  - Claim 2:識別に必要な最小の長さは、接頭辞49・接尾辞5で、主張の κ₀・κ−κ₀ 以下でした。
  - Claim 3:長さ4以下のすべての符号語列で同期が成り立ちました。
  - Claim 5:トークンの数え上げと長さの公式が成り立ちました。
  - L_n が型なしで代替可能であることを確かめました。n = 2(Python で全数)と n = 3(C++ のハッシュで全数。因子 6,831,910 個、違反0)です。
  - 陰性対照として、L₃⁻ では型なしの違反が 1,504,027 組検出され、検査器が違反を見逃さないことを確認しました。
- **ビルド:** `latexmk -pdf main.tex` で英語版27ページ、警告なしでした。差分パッチは現行の main(#402 マージ後)に `git apply --check` で当たることを確認済みです。

## 判断が必要な点

1. **日本語版の同期**はまだです。採用が決まれば `main_JP.tex` 側の §4 を同じ構成で書き直し、`check_alignment.py` を再固定します。
2. **ページ増(+2)。** 削るなら次の2案があります。
   - Step 1 を Step 6 の中に吸収する(約 −0.2 ページ)。
   - Claim 5(a)(b) を1段落にまとめる。

   ただし、厳密さが下がらない範囲では +1.5 ページ前後が下限だと見ています。
3. **定理4.2の主張に定数を入れたこと**が、「数学はいじらない(微修正は可)」の範囲に入るかどうか。内容は強めておらず、証明中と Lean の値を主張に出しただけです。O(n) 表記に戻すこともできます。
4. **L_n⁻ は型なしでは代替可能ではありません**(検査で確認しました)。原稿は正しく ∼_s-代替可能とだけ書いていますが、「型があるからこそ1語だけ削れる」という点は意義の説明に使えます。1文の注記を入れるか、検討してください。
5. 採用した場合は、`COVERAGE_CURRENT.md` の補題4.1・定理4.2の行を、新しい Step/Claim 構成に合わせて再照合する必要があります。
