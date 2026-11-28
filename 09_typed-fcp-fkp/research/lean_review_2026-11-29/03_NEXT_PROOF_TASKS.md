# 次の検証タスク（共通ライブラリ優先）

1. CIの新規ビルドを確認し、失敗時はログに従って修正。`#print axioms` の出力を監査し、sorryAx や未承認の独自公理がないことを確認。`lake-manifest.json` の固定も別途行う。初回bootstrapが成功していても本ラウンドの成功とは区別する。
2. 01の `MixedDerives` と `LeastClosedLanguage` の一致を既存定理の探索・必要な補題で確立。有限CFG構造（有限N、有限P、初期記号集合）を一つのAPIとして接続する。空語、空右辺、単位規則、複数初期を排除しない。
3. 型付き文法の product refinement と reaching contexts を共通 `CFG/` で形式化。SPP の rule-closed semantics と実際の有限導出を結ぶ。
4. 09 `lem:reduction` の exact statement audit を完了。strong/weak/very weak FCP/FKP、kernel-augmentation、型の細分化を定義する。
5. 五文字倍化族の G_n と型付き H_n の導出言語を正確に同定。node occurrence、unique parsing、置換補題を証明。旧六文字版とは区別する。
6. 一般の有限言語の最小導出木で、同一非終端反復排除、境界をまたぐ chain、位置分割、piece の数・長さの上界を証明し、capture と結合する。実際の theorem statement と `thm:general-lower` の対応を明記。
7. Theorem A と C の族への適用、mixing と frame-total の単射、総長の加法下界を独立に構築。
8. 学習器の正確な候補生成と有限テストを 01 の現行 Rec_s も含めて再利用可能にし、データ上界・下界を証明。
9. Theorem B の厳密性の例を独立に処理。引用した KY2017 結果は原典の仮定と定式化を照合し、未証明の imported statement と内部証明を区別。弱FCP反例のAppendixは専用監査。

受入基準：各定理について TeX blob、label、Lean declaration、同値な定式化への橋渡し、ビルド結果、公理依存を記録。単に #check が通ったこと、有限計算が成功したこと、または弱い抽象版の証明だけで、原稿定理を検証済みとは呼ばない。
