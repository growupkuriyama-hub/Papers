# S6 — 旧版との機械照合
GitHub connector で両 TeX 全文を取得し、JavaScript の正規表現で lemma,theorem,proposition,corollary,fact,definition,remark,openproblem,example,proof 環境を抽出。label で statement を、直前 statement の label で proof を対応付け。mainthm は別扱い（旧3→新4）。frame(s)→context(s), exemplar(s)→kernel(s) を単語境界で置換した比較も実施。
- 旧76、新76環境。完全一致60、用語置換で一致10、残り差分5、削除1、新設1。op:reverse の an→a を文法修正として許すなら71一致、差分4、削除1。
- proof 31→31、文字単位完全一致30。残り1も単語置換後一致。証明の数理内容の差分はこの照合では見つからない。
- 変更された既存環境: Fact ky（旧444→新420、§7参照追加）、Def presentation（旧582→新568、別名削除）、prop:learners（旧608→新1246、above）、rem:uniform-known（旧1168→新1449、Introduction 参照削除）、op:reverse（旧1659→新1657、an→a を伴う置換）。削除 ex:toy、新規 rem:Hn-total。
- label 削除 ex:toy,sec:deletion。追加 sec:lower,sec:upper,rem:Hn-total,sec:total。ref/eqref/pageref の宛先が存在しないもの 0。これは TeX コンパイル検証の代替ではない。
 
## I17 MINOR (L1449–1459)
組み替え記録の差分一覧に rem:uniform-known の 'positive data alone (Section~\\ref{sec:intro}).'→'positive data alone.' が載っていない。数字71/76は記事 an→a を正規化すれば成立するが内訳を訂正し、new remark / mainthm を別に記録。原稿の修正は必須でない。Lean を実行していないため証明環境の一致と Lean 検証の成功を同一視しない。