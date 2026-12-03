# S6_related

CEH 2010, Def.24 では生成可能語 w ごとに D(k)⊆D(w) の k を選ぶ。4.6 の包含操作の先例であり、4.7 の任意の t と個々の拒否を保つ両側の長さ保証を含まない。同論文 §7.2 末尾は DFA 状態数に対する CBFG 核サイズの最悪時指数性を述べる。有限言語の同一 CFG の二種類の明示 witness を比較した定理ではない。原文と照合：https://jmlr.org/papers/volume11/clark10a/clark10a.pdf 。

KY 2017 の Prop.10 の証明には実際に kernel terminal rules の追加と閉包等号がある。これだけでは短い共通文脈は得られない。Thms.3–6 は安定出力の性質と成功方向を区別しており、Fact 2.3 の利用は適切。https://makotokanazawa.ws.hosei.ac.jp/publications/swvwfckp.pdf 。KY 2023 は商からの extended regular closure と表現力を扱い、4.7 の有限長保証や 4.8 の同じ文法での下界を与えない。https://proceedings.mlr.press/v217/kanazawa23a/kanazawa23a.pdf 。

Bucher et al.、Hetzl–Wolfsteiner は production complexity/cover complexity を比較する。後者が許す有限上位言語による cover と、本稿で開始言語の正確さを保ち内部成分だけ広げる SPP は異なる。Filmus の文法自身の下界とは H_n の小さい CFG により区別できる。https://doi.org/10.1016/j.tcs.2019.04.014 。この範囲で4.7/4.8の同一の定理は見つからない。

KY 2021 Theorem 5 の生成規則には実際に S→S_i #d^i があり、語への印で成分を識別する先例。例6.8(i)の明示的な出典は正しい。6.10 の新規性はタグ一般ではなく、短いタグで全成分を単一の商にしつつ、元の capture の破れを左端で局所化して**同じタグ付き言語**の全核表示に下界を残す点。検索した先行研究にこの同時結論は見当たらなかった。https://proceedings.mlr.press/v153/kanazawa21a/kanazawa21a.pdf 。Yoshinaka 2011/2012 は dual/primal の学習と統合、2015 §8 は signature による学習類の比較で、本稿の定数つき witness 長とは異なる。書誌と対象を著者の所属機関の公表リスト、ACL版、Clark–Yoshinaka のサーベイで確認。https://www.iip.ist.i.kyoto-u.ac.jp/publication/ ・ https://aclanthology.org/W15-2308/ ・ https://alexc17.github.io/static/pdfs/topics_clark_yoshinaka.pdf 。

Clark のランダム文法については https://proceedings.mlr.press/v57/clark16.html 、Coste–Nicolas の会議年2018・PMLR刊行2019は https://proceedings.mlr.press/v93/coste19a.html で確認。L311–316 の自己引用は同じリポジトリの固定版 01_fixed-h-cfg/main.tex の bracketed family、fiber-min、区別対を照合した。arXiv v5 の配信本文自体は取得できず、版間での命題番号の同一性までは独立に認定しない。網羅的な優先権の証明はできないため L319 の限定は維持する。

### Q10 · MINOR · main.tex L316–324,1350–1353

タグの仕掛けと新しい下界の区別が関連研究段落では遅い。KY 2021 Thm 5 で既に補助接尾辞が非終端を商で識別する。例6.8まで読まないと双方の寄与が切り分けられない。

修正案　At L317 add: ‘Index tags for exposing components occur in KY 2021, Thm. 5. Our tagged construction preserves a quantitative kernel lower bound for the augmented language.’

### Q11 · MISSING-REF · main.tex L1253–1270,1300–1308

mixing で使う部分木交換と古典的 interchange の関係を示せる。部分木交換から不適合を示す技法の先例。6.7 の文脈長つき定量評価そのものを帰属させるものではない。実在をSIAMの DOI と dblp 双方で確認。

修正案　Add a short comparison with W. Ogden, R. J. Ross and K. Winklmann, An ‘Interchange Lemma’ for Context-Free Languages, SIAM J. Comput. 14(2), 410–415 (1985), https://doi.org/10.1137/0214031 (https://dblp.org/rec/journals/siamcomp/OgdenRW85.html).
