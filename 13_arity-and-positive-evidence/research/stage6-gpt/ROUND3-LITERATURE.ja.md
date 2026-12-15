# Round 3 — 原典照合

基準 main 9159c249855ede270a728d0c31eb7aaa4eb73e9c。プロジェクトマスターv33とReader 07,14を直接参照。ZIPは /mnt/data に存在せず、今回も未取得。private Research-Libraryの個別canonical PDFは今回再取得していない。以下はReader mirror checked。原典の転載なし。

## 1. Factorization forests — 今回は依存を外せる
Kufleitner, The Height of Factorization Forests, MFCS 2008, LNCS 5162, pp.443–454, Theorem 1 p.450（Reader 14 p.9）。有限半群Sへの準同型のfactorization forest height ≤3|S|−1。掲載証明は簡単のため≤3|S|を示すと明記。現稿Widthの対半群T×Tに対する3|T|²は正しい使用。
今回のW2/E2はこれを引用して置き換えるのでなく、有限状態の反復を露出性へ帰着し、因子化森自体を不要にした。
英語main.texおよび全10 inputファイルを検索。Simon1990/Kufleitner2008の数学的使用はperiod.texのWidthのみ。classification.texのM11 roadmapおよびreferences.texの書誌も調整候補。日本語版・Lean・他の資産について全件確認したとは言わない。

## 2. Interchange lemma — 依然必要な橋
Ogden–Ross–Winklmann, An “Interchange Lemma” for Context-Free Languages, SIAM J. Comput. 14(2), 1985, pp.410–415, Lemma 2 / Interchange Lemma p.412（Reader 14 p.87）。固定長nの受理語集合Q_n、2≤m≤nから、同じ左右長を持つ中間部分（m/2<長さ≤m）を交換できる部分集合を|Q_n|/(c_L n²)以上抽出。CNFでc_Lを非終端数とする証明。
今回のT2は既存Crossingを使う。指数の和で選んだ実際の短い代表語の長さは可変なので、ORWの等長仮定をそのまま移せない。交差位置の印と交換相手の排除条件は残る。
前回までのMengel–Vinall-Smeeth Prop.7、Kimelfeld–Martens–Niewerthの対応は、この障害を解かないとする判断を維持。

## 3. Greenの関係・局所群
Reader 07 の Pin, Mathematical Foundations of Automata Theory, Chapter V §1, Proposition 1.13, printed p.105（Reader p.120）。H類が冪等元を含むこと・積がそのH類に戻る二元の存在・群であることの同値、および任意の部分群はH類内に含まれること。
T1はこの一般理論と整合するが、右作用の像集合への制限だけで直接証明できるため新たな外部定理は本文に導入しない。
T2の有限群帰還はg個の連続因子から接頭積の反復を取るだけ。非可換群でも可。Reader 12の一般zero-sum/Davenport定数や全要素積集合の定理を必要としない。今回は12の原典定理番号・頁の追加照合は行わなかった。

## 4. その他
E2の最後の出現による分解は有限状態経路の初等的な議論。固定原始根の事実は既存BPR引用と同じ数学を使う。新規原典の定理番号は今回再照合していない。
R1–R4の再監査ではRound 2の原典記録を維持。新規外部文献探索はW2/E2/T2の直接証明を優先して実施していない。07/14以外の新規原典群を全件調査したとは報告しない。
