# S7_claims

タイトルは有限言語での存在分離として CFL に対するタイトルと両立する。全 CFL に対する二方向変換を暗示する語はない。固定版の PAPER09_COVERAGE.md・PAPER09_SOURCE_INTERFACES.md・Lean 宣言本体を照合した。原稿掲載の URL は実際に Papers の KuriyamaMathlib ディレクトリを aa58e5a で取得できる。別リポジトリへのリンク切れとは判定しない。lean-toolchain も一致。GitHub の該当 SHA の check-runs と workflow を照合し build、weak-fcp-focused 共に success を確認。今回ローカルでの Lean 再ビルドはしていない。https://github.com/growupkuriyama-hub/Papers/actions/runs/47057195490 。

| 原稿 | 固定版で確認した境界 |
|---|---|
| 4.7、6.9、6.10(b) | bounded separator/SPP、局所捕獲、整数二乗版と型付きの下界が対応表にある。 |
| 4.8(a,c) | nonprincipal_parameters は RHS と核長の上限。VNT/WNT の要素数は対応表自身が by inspection と記す。nonprincipal_inlined_presentation は文脈の長さ達成を含む。 |
| 4.8(b) | 初期 S と特定規則を含む任意文法への定理で具体的文法の特殊化。 |
| 6.10(a) | tagged_parameters は非終端数の等号、RHS と文脈長は ≤。本文の最長タグで等号は手計算で従う。全長の等式は別の tagged_total_length にある。 |
| §7 | 安定する run の意味論に関する soundness と具体例の識別宣言あり。原典一般の Theorem 8、(d†′) の cardinality guarantee は外部。具体的な joint theorem の演算仮定は Q08 のとおり。 |
| 5.4,6.2,6.8,7.4 | 後期の追記により旧 pending の多くは解消。7.4 は既存結果との対比・未解決問題で新定理の証明ではない。 |

URL: https://github.com/growupkuriyama-hub/Papers/blob/aa58e5a/KuriyamaMathlib/PAPER09_COVERAGE.md 。宣言の有無、数式の手帰結、正しい同一性を区別する。

### Q12 · OVERCLAIM · main.tex L99,335–345,1845–1855

Fact 2.3 以外の全結果を機械検証したという断言は固定版の記録より強い。対応表は宣言レベルと明記し、4.8(a,c)の二つの非終端数は by inspection。6.10(a)の有界量が実際に最大をとることまで tagged_parameters の命題ではない。学習の外部定理・追加標本の個数保証も例外。CI成功はこれらの量化を変えない。

修正案　Abstract: ‘Lean 4 formalizations accompany the main results.’ Introduction: ‘The inventory distinguishes checked declarations, immediate paper-level counts and external learner theorems.’ List the two cardinalities and external Algorithm 3 interface, or add exact declarations and update the inventory.

### Q13 · OVERCLAIM · main.tex L1809–1814

一般の観測子上界の仮定を『ideal が削除語を分離する』まで縮めている。6.4は元表示について初期記号が右辺に現れないこと、および全ての非初期文脈が ideal を強制することを明示的に要する。単に L から一語をフィルターできるという条件だけでは同じ文脈を使う証明は働かない。

修正案　Write ‘Under the forcing-context and start-symbol hypotheses of Theorem 6.4, if the ideal filter deletes exactly w, …’.

**複数削除に対する具体的な帰結。** B(x,y)=[xy], U(x)=⟨x⟩ と書く。L′ を深さ n のうち標識が2個以上の項全体とする。完全非標識項 w*_n の最右の高さ2部分木 B(B(a,a),B(a,a)) の直前の語を R、これに続く祖先の閉じ括弧列を s=]^{n−2} とする。T=B(U(a),U(a))s、T°=B(U(a),B(a,a))s。任意の yT∈L′ で末尾の高さ2部分木は 2.6 によりノードであり、残りの閉じ括弧からその n−2 個の祖先は全て二分で、すべて右の子を経由する。T→T° で同じ高さの合法項のまま標識が2個から1個に減る。従って yT°∉L′ ⇔ y が無標識。各左兄弟は所定の高さの唯一の無標識項なので、そのような y は R に限る。逆に RT∈L′, RT°∉L′。これで (4.1) が成り立つ。|R|=(3·2^n−2)−10−(n−2)=3·2^n−n−10。n≥3 で4.3/4.4から、型付き・非型付きとも積≥3·2^n−n−10、全長≥2√(3·2^n−n−10)。6.2の二標識観測と組み合う。独立スクリプトで n=2,3,4 の例外数が全て1、|R|=0,11,34 と確認した。これは査読での短い推論で、既存 Lean 成果物の範囲に含めない。

### Q14 · OVERCLAIM · main.tex L1826–1832

複数削除の例『標識2個以上』に対する核下界を見落としている。上記の T と T° で本文の capture 条件がそのまま成立する。一般の複数削除に対する一律の判定条件がないことと、この指定例に下界がないことを分けるべき。別件として6.7の文脈下界は mixing であり、全下界が capture を要求するわけではない。

修正案　Replace the opening by ‘Our capture-based kernel bounds assume finiteness.’ Give the height-two suffix argument for the two-mark example. Reserve the limitation for arbitrary sets of deletions. The exactly-one-mark comparison of Prop. 5.5 is unaffected.

Funding と利益相反は単著の否定申告として具体的。データなしは empirical data に限定され、計算検算のコードリンクもある。L1857の SHA でタグ検算スクリプトへのアクセスを確認した。Use of AI tools は Claude と ChatGPT、証明・文章・検算・Lean の各用途、正確性と独創性について責任を負う人を特定している。専用の申告段落として十分に読める。World Scientific の AI position statement の原リンクは今回の取得経路で直接開けなかったため、方針本文を収録した資料と公開要約も照合した。ツールと使途の明示、人間の責任が焦点で、モデル版の明記や別紙提出が IJFCS の必須要件とは認定しない。https://www.worldscientific.com/authors/position-statements/ai-tools ・ https://www.enago.cn/responsible-ai-movement/publisher-ai-guidelines/wsp-ai-guidelines 。同誌固有の公開組版資料 https://worldscientific.com/sda/1037/ws-ijfcs.pdf に特定の declarations 見出しの義務は見当たらない。
