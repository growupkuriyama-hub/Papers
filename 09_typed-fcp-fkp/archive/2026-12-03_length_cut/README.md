# 2026-12-03 に論文 09 から削った内容の退避

2026-12-03 には、全体査読への対応と、IJFCS の目安の長さ（例外もあるとしたうえで、IJFCS の版面でおよそ 25 頁）に近づけるための圧縮を行った。そのとき本文から削った内容を、ここに残す。削る前の原稿はどれも英日そろってこのフォルダにある。

| ファイル | 状態 |
|---|---|
| [`main_265762a_before_review_fixes.tex`](main_265762a_before_review_fixes.tex)、[`main_JP_265762a_before_review_fixes.tex`](main_JP_265762a_before_review_fixes.tex) | 全体査読への対応の前（commit `265762a`、31 頁） |
| [`main_before_cut.tex`](main_before_cut.tex)、[`main_JP_before_cut.tex`](main_JP_before_cut.tex) | 第 1 回の圧縮の前（commit `635fb5f`、31 頁） |
| [`main_before_cut2.tex`](main_before_cut2.tex)、[`main_JP_before_cut2.tex`](main_JP_before_cut2.tex) | 第 2 回の圧縮の前（commit `24a9a8e`、30 頁） |

圧縮の後の英語版は 26 頁（最終頁は約 3 分の 1）になった。以下の行番号は、それぞれのファイルの英語版のもの。

## A. 全体査読への対応で削ったもの（著者の判断、`main_265762a_before_review_fixes.tex`）

- **Lean の申告**：
  - Abstract の最後の一文「All results except a cited fact are formalized in Lean 4.」（99 行）
  - 序論の段落「Formal verification」（335〜345 行）
  - Data and code availability のうち Lean のリポジトリ、`PAPER09_COVERAGE.md`、番号の対応表への言及（1846〜1855 行）
  - AI 利用の申告のうち「developing the Lean 4 formalization」と、形式化の範囲への言及（1862〜1866 行）

  Lean の形式化そのものは、リポジトリの `KuriyamaMathlib/` に残っている。
- **旧命題 4.6（一語の核に対する短い文脈）の単独の主張と証明**（761〜786 行）：定理 4.6 の系 4.7 にまとめた。
- **Algorithm 3 の段落の旧版**（1695〜1705 行）：∩ だけの演算集合に短い最初のデータの主張を広げていた（Q08 で偽と判定）。

## B. 第 1 回の圧縮（候補 1〜5、`main_before_cut.tex`）

- **§7**：
  - 学習器と型付きの学習器の定義、命題 7.1 の証明、$\mathsf{Rec}_s$ の定義の列挙、補題 7.2 と系 7.3 の証明を短くした。
  - 旧注意 7.4（固定型付けの論文との関係）は一文にした。
  - 「typed analogue of KY Thms 5–6 は主張しない」の一文を削った。
- **Algorithm 3 の段落の詳しい版**（1709〜1743 行）：ChatGPT の査読で確認済みの版。内容は次のとおり。
  - $r\ge2$、塊の長さの上限 $s\ge1$、∩ を含む任意の演算集合での安定時の下界
  - 8 演算のガード付き SPP、$d=u_n$ または $b_n$（$|b_n|=(n+1)^2$）
  - (d$^{\dagger\prime}$) の履歴の限定、$n\ge20$ でブール演算だけでは足りないこと
  - $\Omega=\{\cap\}$ でも長い原子による同定は排除しないこと
- **§8**：命題 8.1 の証明の詳しい版、「$r,k$ を固定すると型付けは主学習器のクラスを広げない」の段落、$\{a^mb^n:m\ne n\}$ の段落。
- **短くしたもの**：
  - 例 6.9 の (ii)(iii) の論証
  - 命題 5.5(b) の証明
  - 命題 5.2 の後の議論、注意 5.4
  - 定理 6.8 の後の段落
  - §2 の SPP の例と、クラスの包含の段落

## C. 第 2 回の圧縮（候補 1〜4、`main_before_cut2.tex`）

1. **所属質問を用いる学習器の部分（§7）**：
   - 表 2（学習器のデータの下界）
   - 学習器の定義の段落「The learners」と命題 7.1（型付きの学習器の健全性）（1470 行から）
   - 小節「Learners with membership queries」（1578 行から）：系 7.4（主学習器の収束時のデータ）、命題 7.5（双対学習器の反駁による下界）、Algorithm 3 の段落

   §7 は「A data lower bound for learning from positive data」と改題し、正例からの再構成（補題・系）だけを残した。あわせて Leiß (2014) を参考文献から削った。
2. **§8（観測器の細分）全体**（1661 行から）：命題 8.1（文脈と核の双対性）と、その後の一文。あわせて、それに依る未解決問題 9.3（強 FKP の細分についての反単調性、1726 行）を削った。序論の「Refining the observer」の内容、Abstract の該当句、注意 5.4 の命題 8.1(c) への参照も直した。
3. **例 6.9（平らな例）全体**（1334 行から）：未解決問題 9.1 の括弧書きと、§6 の札の小節の書き出しも直した。
4. **命題 5.5（印がちょうど一つ）**（1024 行から）：注意に格下げし、証明を外して、主張の要点と短い理由だけを残した。

## 本文に残っているもの

定理 A〜D、§4〜§6 の主張と証明（番号の繰り上がりを除く）、命題 6.3（印が二つ以上）、正例からの学習のデータの下界（補題 7.1・系 7.2）。
