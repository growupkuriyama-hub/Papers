# S6_related

CEH 2010, Def.24 では生成可能語 w ごとに D(k)⊆D(w) の k を選ぶ。4.6 の包含操作の先例であり、4.7 の任意の t と個々の拒否を保つ両側の長さ保証を含まない。同論文 §7.2 末尾は DFA 状態数に対する CBFG 核サイズの最悪時指数性を述べる。有限言語の同一 CFG の二種類の明示 witness を比較した定理ではない。原文と照合：https://jmlr.org/papers/volume11/clark10a/clark10a.pdf 。

KY 2017 の Prop.10 の証明には実際に kernel terminal rules の追加と閉包等号がある。これだけでは短い共通文脈は得られない。Thms.3–6 は安定出力の性質と成功方向を区別しており、Fact 2.3 の利用は適切。https://makotokanazawa.ws.hosei.ac.jp/publications/swvwfckp.pdf 。KY 2023 は商からの extended regular closure と表現力を扱い、4.7 の有限長保証や 4.8 の同じ文法での下界を与えない。https://proceedings.mlr.press/v217/kanazawa23a/kanazawa23a.pdf 。

Bucher et al.、Hetzl–Wolfsteiner は production complexity/cover complexity を比較する。後者が許す有限上位言語による cover と、本稿で開始言語の正確さを保ち内部成分だけ広げる SPP は異なる。Filmus の文法自身の下界とは H_n の小さい CFG により区別できる。https://doi.org/10.1016/j.tcs.2019.04.014 。この範囲で4.7/4.8の同一の定理は見つからない。
