# Lean の主張と原稿の文面の照合（2026-12-01）

対象：
- 原稿：main の `09_typed-fcp-fkp/main.tex`（blob `2204a7609a9ad6956ffd6718b1c0a94713041612`。Lean 側の対応表 `PAPER09_COVERAGE.md` が照合に使った blob と同一。以後 main.tex は変わっていない）
- Lean：ブランチ `kuriyama-mathlib/bootstrap` の `3b9d5c0`（phase 86）。CI 実行 46482546241（`3b9d5c0`）で、ライブラリ全体のビルドと論文 09 の命題ごとの監査がどちらも成功。`sorryAx` 0 件、使用公理は propext・Classical.choice・Quot.sound のみ。

方法：対応表の 34 項目について、原稿の命題の文（仮定・量化子・数値・添字）と、対応する Lean の宣言の型（仮定と結論）を一つずつ並べて読んだ（Claude による照合。宣言の名前だけでなく、定義 `SoundPrefixedPoint`・`exemplars`・`closure`・`typedClosure`・`RuleFiberConsistent`・`boundedSingletonFrames`・`productionLength`・`frameLength`・`kernelLength`・`MarkNT`・`oneMarkLanguage`・`ObservationSubstitutable`・`RecCharacteristic`・`DualStabilizes`・`PrimalStabilizes` も確認）。

## 結論

**原稿の主張より弱いことしか Lean で示されていない箇所はない。** 添字のずれ（Lean の `n+1`・`k+1` と原稿の $n$）はすべて正しく対応している。Lean のほうが仮定が弱い（一般的な）箇所は多数あるが、原稿の主張はその特殊な場合として従う。

以下の 5 点は「機械検証の範囲」として注記しておく（いずれも原稿の誤りではない）。

1. **事実 2.3**（KY2017 の結果）：引用した外部の定理で、Lean は (a) の核の追加の部分（`addKernelRules_closure_eq`）と (c) の分離の証人を持つが、(b) の学習器の一般定理は再証明していない。
2. **命題 3.5・§5 の学習器**：学習器は「データの列 $D_t$ と、仮説（規則と初期記号）が段階 $i$ 以降変わらないこと」の実行モデルで形式化されている（`DualStabilizes`・`PrimalStabilizes`）。原稿の「段階 $i$ で収束する」はこの安定化にあたり、$L_*\subseteq L(G)$ は仮定せずリセットの規則から導かれている（`primal_run_sound` など）。実行可能な学習器そのものや、収束が起きることの証明は対象外（原稿も主張していない）。
3. **系 5.4 の後半**（$\|D_i\|\ge((3\cdot2^n-n-5)/(r+1))^{1/(2k+2)}$）：Lean は前半の不等式 $(\|D_i\|+r)\|D_i\|^{2k+1}\ge3\cdot2^n-n-5$（`primal_convergence_sharp_bound`）まで。後半は $\|D_i\|\ge1$ なら $\|D_i\|+r\le(r+1)\|D_i\|$、$\|D_i\|=0$ なら左辺が 0 で自明、という初等的な帰結で、手で確認した。
4. **Kanazawa の Algorithm 3 の段落**：Lean は長さ $\le(n+1)^2$ の短い初期データの存在、正規化した原子の被覆（文字の順序の両方の場合）、$k\ge8$・$r\ge2$・$s\ge1$、安定化後に長さ $\ge3\cdot2^{n-1}-2$ の追加データが要ることを示す。ただし (i) Algorithm 3 が $M_n$ を同定すること（Kanazawa 2023 の Thm. 7・8）は外部の定理、(ii) 長い追加データの結論は原稿の添字で $n\ge5$ について示されている。原稿の文は「多項式長に収まらない」という漸近的な主張なので、これと矛盾しない。
5. **命題 4.3**：Lean は各非終端記号が長さ $\le2n$ の文脈一つで強 1-FCP を持つことを示す（`frameGrammar_presentation`）。原稿が名指す具体的な文脈 $(\Lce^{n-k},\Rce^{n-k})$・$(\eps,\eps)$ は Lean の主張の型には現れない（存在の形）。命題 4.2(b) の文脈は `markedFrames` として具体的に一致する。

## 項目ごとの対応

| 原稿 | Lean | 照合 |
|---|---|---|
| 補題 2.1 | `closure_product_subset`、`rhsSet_closure_subset` | 一致 |
| 補題 2.2 | `reaching_context_sound` | 一致 |
| 事実 2.3 | `addKernelRules_closure_eq` ほか | 外部（注 1） |
| 補題 2.5 | `allowed_yield`、`allowed_language`、`allowedRules_finite` | 一致。型付きの場合は許容条件 $\pi(\nu)=\sigma(A)$ で、型なしは条件なしで具体化 |
| 補題 3.1・3.2 | `typed_polar_galois` ほか、`rhs_frames_insensitive` | 一致 |
| 命題 3.5 | `dual_run_sound`、`primal_run_sound`、`stable_*_sound` | 一致（注 2） |
| 補題 3.6 | `typed_kernel_spp_iff`、`typed_kernel_reduction_semigroup` | 一致（Lean は一般の観測で `RuleFiberConsistent`） |
| 補題 4.1 | `Tree.locate_slot`、`prefix_rigid`、`fullLanguage_replace` | 一致 |
| 命題 4.2 | `fullLanguage_singleton_kernel/frame`、`markedGrammar_frame_presentation`、`markedGrammar_semigroup_strong_one_kernel`、`markedGrammar_untyped_kernel_spp`、核の長さの上界と到達 | 一致（$2n$ 個、$6n-4$ 規則、$\rho\le4$、$\kappa=\max(3\cdot2^{n-1}-2,2n+1)$） |
| 命題 4.3 | `frameGrammar_presentation` | 一致（$n+1$ 個、$2^n+2n-2$ 規則、$\rho=3n$ 到達、文脈 $\le2n$）。注 5 |
| 補題 4.4・4.5 | `grammar_kernel_capture`、`one_word_deletion_capture`、`rightmost_capture` | 一致 |
| 定理 4.6 | `general_kernel_lower_bound` | 一致（Lean は核が無限集合でもよい） |
| 定理 4.7 | `deleted_kernel_lower_bound`、`deleted_typed_kernel_lower_bound` | 一致（$n\ge2$、型なし・型付き） |
| 命題 4.9 | `oneMark_*_lower`（4 種）、`oneMarkLanguage_minimum`、`oneMarkRules_initial_language`、`oneMarkProductions_card`、`markNT_card`、`oneMarkRules_rhs_bound/attained`、`oneMarkRules_strong_frame/kernel`、`oneMarkFrame_length`、`oneMarkKernelWord_length/max_attained` | 一致。(a) の型付きの枠は「空でない語の型のファイバーが無限」という仮定で、原稿の「ファイバー $F_\mu$（$\mu\in\mathsf S$）が無限」と同じ。Lean は $n=1$ も含む |
| 命題 4.10 | `singleton_short_frames_eq`、`singleton_short_separator`、`boundedSingletonFrames_finite`、`singleton_short_frame_spp`、`singleton_short_typed_frame_spp`、`singleton_frame_parameter_bound` | 一致（$B=2|N|\rho\max(\kappa,1)$、すべての語 $t$、有限言語、型付きも。大きさは $\rho|N|\max(\ell,1)$ の正規化どおり） |
| 補題 5.1 | `rec_kernel_spp`、`fullRec_kernel_spp`、`recRules_rhs_bound`、`sampleFactors_card` | 一致（$\Ccf s$ は `ObservationSubstitutable`、$\rho\le2$、$|N|\le\|K\|^2/2$） |
| 系 5.2 | `rec_data_lower_bound`、`fullRec_data_lower_bound`、`rec_characteristic_lower_bound` | 一致 |
| 系 5.4 | `primal_convergence_sharp_bound` | 前半一致、後半は手で確認（注 3） |
| 命題 5.5 | `untyped_dual_convergence_bound`、`typed_dual_convergence_bound` | 一致（$n\ge2$、$r\ge2$、$k\ge1$、$w^*_{n-1}$ が $D_i$ の語の因子） |
| Algorithm 3 の段落 | `extended_theorem8_hypotheses`、`extended_short_start_long_additional`、`extended_additional_pool_bound` | 注 4 |
| 命題 6.1 | `observation_duality_classes` ほか | 一致 |
| 命題 6.2・6.3 | `L_fine_strong`、`L_not_coarse_veryWeak`、`L_not_untyped_veryWeak`、`LK_coarse_strong`、`LK_not_fine_veryWeak`、`frame_strict_*`、`kernel_strict` | 一致（具体的な証人の所属・非所属まで） |
| 命題 6.4 | `weakFCP_nonmonotone_full` | 一致（(a) 型なし・$s_0$ で弱 2-FCP、(b) すべての $k$ で $h$ では不可、$k\ge2$ で包含が破れる） |
| 命題 6.5 | `ideal_language`、`ideal_frame_spp`、`ideal_frame_strong`、`ideal_nt_card`、`ideal_rhs_bound` | 一致（初期記号が右辺に出ない、非初期の文脈がイデアルを強いる） |
| 命題 6.7 | `markedGrammar_total_upper`、`deleted_(typed_)kernel_total_length` | 一致（全長 $\le5(6n-4)+2n(2n+1)$、見本の全長 $\ge2\sqrt{3\cdot2^n-n-5}$。全長の定義は定義 3.4 と同じ） |
| 定理 6.8 | `general_gap` | 一致 |
| 補題 6.9・6.10 | `marked_node_context_bound`、`path_mixing` | 一致 |
| 定理 6.11 | `frame_production_lower_bound`、`(untyped_)frame_total_length_squared` | 一致（$(3\cdot2^{j-1}-1)(\ell+1)\sum|\alpha|\ge2^{n-j}$、全長 $\ge2^{n/2}$） |

例 6.12 と注意 4.8・5.6・6.6 は対応表の対象外（補足的な部分）。
