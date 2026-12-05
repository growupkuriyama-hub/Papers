# 10 — Transfer to LLM research, scope, and next experiment

## 何が LLM 研究者にとって使えるか（現時点、範囲を限定して）
1. **Coverage の精密化の候補（数学）**：Chang らの coverage は「任意の index set を任意の文脈で、任意の順に代入する path 閉包」。06 の再構成器は同じ証拠から「入れ子（laminar）な代入だけ」を許す。正例上で LReach ⊆ Cover_1 が一般に成り立ち（Thm A.1）、差は**重なり合う index set の逐次連鎖**を要する項目に限られる（Prop A.3 の明示的証拠）。これは「coverage 内の未観測組合せのうち、どれが実際に難しいか」を予測する候補規則になる。
2. **評価設計上の注意（実務）**：入力中の引数の物理配置を変える実験では、隣接対の統計（bigram support、Pruthi の D_pair）がそれだけで D4 型の順序効果を生む（Prop A.5）。配置効果を「構造的」と主張するには隣接対統計の統制が必須。
3. **ニューラル側の観察（toy、探索的含む）**：5 語の正例 LM では、Chang で被覆されるが laminar 到達不能な語が、bigram・ペア被覆を統制しても低く評価された（形の間の比較）。しかし**スロット順序だけを変える操作では、global-attention Transformer の組合せ部分（A-half）に効果はゼロ**。06 の「交差配置が汎化を妨げる」は、この Transformer には移らなかった。

## 移らないもの（明示）
- fan-out・trace・observer を attention head・層・隠れ次元と対応づける根拠はない（今回も使っていない）。
- 06 の exact reconstruction は正例・有限支持。MLE LM は未観測語に質量を与えない（Prop P0）ので、POS の結果は inductive bias の測定であって 06 の定理の検証ではない。
- 5 語という極端な小データの結果を、通常規模の学習に一般化しない。

## 次の一つの実験（決定的にするもの）
**FUNC-overlap at scale.** 3 項の群積 y = x1x2x3（非可換群、結合法則により {1,2}, {2,3} に真の機能同値が生じる）。訓練密度を Chang の 2-hop scaling で in-domain 汎化が起こる範囲（n^{2.26} 程度以上）に置きつつ、test を L（単一 index set で到達）/ P（交互の重なり連鎖でのみ到達＝Chang 被覆・laminar 非被覆）/ U（非被覆）に層別。統計量 Q = (acc_P − acc_U)/(acc_L − acc_U)。**Chang 予測 Q≈1、laminar 予測 Q≈0。** 事前登録の判定：Q の 95% CI が 0.5 未満なら laminar 支持、0.5 超なら Chang 支持。コードは `code/func_overlap_data.py`, `code/func_train.py` が既にあり、CPU pilot は記憶領域に留まった（全クラス chance）。必要資源：GPU、または CPU で 10^5 step 級の学習。

## 次の一つの数学命題
**Conjecture A.6（laminar characterization）**：K ⊆ X_{k,r}、h_slot のもとで LReach(K) = K から二区間・K-witnessed・laminar（入れ子か素、親が先）な代入 path で到達できる集合。⊆ は 06 の trace 系から、⊇ は laminar path を anchored learner 導出に実現する構成から。これが成り立てば「Chang coverage − laminar coverage」が正確に記述され、FUNC 版の定義（出力付きでの laminar coverage）への移植が自然になる。
