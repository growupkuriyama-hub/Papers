# 14 — Next round (conditional) and freeze conditions

## 条件付き次ラウンド（A：laminar coverage vs path coverage）
**前提資源**：GPU（単一で可）または長時間 CPU。外部 API・有料資源は不要。

1. **数学（先に）**：Conjecture A.6 を (a) 312 ケースで計算検証（laminar path 閉包を実装し `laminar_reach` と比較）、(b) 一般 k, r で証明。失敗したら最小反例を記録し、正しい laminar 閉包を定義し直す。
2. **FUNC-overlap（事前登録してから）**：`code/func_overlap_data.py` / `func_train.py` を用い、S4 と A5（＋可能なら PSL(2,7)）で、L/P/U の各クラスが十分な大きさを持ち、かつ L の正答率が chance を明確に超える訓練密度・学習長を pilot で決め（pilot は別ディレクトリ・開示）、その後に Q = (acc_P − acc_U)/(acc_L − acc_U) を 5 seeds × 2 アーキテクチャで測る。判定は 10_TRANSFER_AND_DESIGN の規則。統制：P と L の witness 数（k）と最短 path 長、出力分布。
3. **POS の残課題**：高次 tuple（triple）被覆の統制で pooled β_reach が残るか。

## 凍結条件（どれか一つで A を凍結）
- FUNC-overlap で Q の 95% CI が 0.5 を上回る（Chang の path coverage が P 項目の汎化を説明）。
- Conjecture A.6 が偽で、laminar 閉包を正しく定義し直しても Chang coverage との差が隣接対・tuple 被覆で説明される。
- triple 被覆の統制で POS の pooled β_reach が 0 を含む。

## 再開しないもの
B, D, E, F, G, H は本ラウンドの理由で凍結。C は「Zhang & Li の正規剰余類観察を、計算モデルを固定した定理として 03 の qcmp/cmp の差で説明できる」見込みが具体化した場合のみ（O5）。
