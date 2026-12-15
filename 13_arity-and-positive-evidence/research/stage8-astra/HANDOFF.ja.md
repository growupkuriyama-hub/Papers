# 再現と引継ぎ

対象ブランチは 13/stage8-astra-mathematical-optimization。基準は b5a1ef92038422926ada7baffe3cc068169f6bf7。独立検討を [c14d852](https://github.com/growupkuriyama-hub/Papers/commit/c14d85224d9ff3924cf4f41d59231125a83ba1bc) で保存し、過去の研究を確認した後に DFA 判定、ランク保存、統合稿を [0638dfc](https://github.com/growupkuriyama-hub/Papers/commit/0638dfc2dddfde07ebd432e9410c9110ec914729) に保存した。研究ディレクトリだけが差分である。

## 再現方法

このディレクトリをカレントにして実行する。Python 3.10 以降、標準ライブラリのみ。組版だけは基準稿と同じ LaTeX が必要。出力先は存在しないディレクトリを指定する。スクリプトは英語9本の Git blob SHA-1 を先に検証し、既存ディレクトリへは書き込まない。

~~~sh
python3 -B pair_graph.py < example.json
python3 -B check.py
python3 -B path_check.py
work=$(mktemp -d)
python3 assemble.py ../.. "$work/draft"
cd "$work/draft"
for pass in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error main.tex || exit 1; done
~~~

基準稿と同じ場所には書き込まない。CANDIDATE-period.tex の末尾にある半群による長い一帰還は別案として残した。組版時にはこの末尾を CANDIDATE-return.tex の DFA 版に差し替える。CANDIDATE-yoshinaka.tex は主たる通常演算子と区別して付録Aに置く。追加の複雑性証明は付録B。英語の研究稿に新たな著者確認を示す宣言は置かず、基準稿の投稿用宣言はコピー対象から外した。正式稿は一切上書きしない。

## 実測

- pdfLaTeX 3回、31頁。最終ログで未定義参照・未定義引用・重複ラベル・Overfull なし。依存表に Underfull hbox 1件。再生成した9本の TeX は組版入力とバイト一致。PDF SHA-256 は 37633159e0910869d195a3730eacc55127ac93e8c475bd047cf682db45bfc4e0。組版日時・環境により PDF のバイト一致は求めない。
- check.py は二文字・状態数1〜3、初期状態0、全遷移表と全受理集合の計5,898件。遷移半群の全列挙で各冪等ファイバーの異なる等長語の存在を二本の走行で判定し、露出を定義通りに検査した。素朴な対探索と線形グラフ探索にも照合。指数側864件、不一致0。さらに三通りの具体的符号と深さ0〜3で153語、40,470箇所の有向交換を検査した。マーカーがちょうど表示位置にあることも検査した。符号検査は綴りと出現交換を対象とする。
- path_check.py は上の5,898件に三文字・1〜2状態の258件を加えた6,156件。選定成分の全路ラベルを部分集合遷移で読み、遷移半群側の主イデアルによる判定と積探索で比較した。各有限事例では語長を打ち切らず全到達状態で一致。これは一般の全称証明を代替しない。
- pair_graph.py の入力は各行が状態、各列が文字の完全遷移表 rows、受理状態リスト final、初期状態 start。番号は0始まり。failure は一穴で指数側かどうか。paths は選定成分の内部辺だけを含み、頂点番号は $np+q$、辺のキーは文字番号。全頂点を始点・終点として非空路を読む。空辞書の頂点は無害。
- 過去記録は STAGE6/7-INTEGRATION、DEGREE8-REMOVAL、NOTATION-POSITIONING、stage6-gpt の初回・Round 2/3 の証明と反例、stage6-claude-independent の RESULTS、stage7-claude の両 PROOFS、round2 の監査・比較・文献・反例を中心に照合した。各研究フォルダの README.md は取得できず、統合索引にある STATUS と個別ファイルを利用した。全ファイルの監査ではない。

## 次の査読での優先点

1. 命題2.11の二方向で、任意の認識射と DFA の作用を取り違えていないこと。前向きは語代表、逆向きは DFA 内での再冪等化。
2. §5の全接頭積は元の解析木の実変更。$j+1$ 予算に定数個の隙間を全て含める。等位相の節点の長さは比較不要。
3. 系7.8の単項鎖で、同じ子の成分間にある分離文字を残す。定数だけの出力は親側で伸ばす。ランク0の境界は明示した。
4. 初期の語数上界と今回の $n2^n$ の状態対集合の個数は別物。DFA 二乗時間は分類判定だけを指す。複雑性付録は単独で外せる。
