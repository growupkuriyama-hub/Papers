# 新しい二箇所の独立査読（ChatGPT、2026-12-03）への対応

- 対象：commit `1e27dbb` の `main.tex`
  - 命題 6.3（at least two marks）
  - 命題 7.6 の後の Algorithm 3 の段落
- 依頼文：[`PROMPT_review_chatgpt_2026-12-03_new_parts.md`](PROMPT_review_chatgpt_2026-12-03_new_parts.md)
- 原本：[`external_review_2026-12-03_chatgpt_new_parts/`](external_review_2026-12-03_chatgpt_new_parts/)
- 総合判定：**局所修正のみで投稿可**。FALSE は 0 件、GAP は 3 件（すべて minor）。

## 判定の要約

- **命題 6.3**：全項目 OK。
  - 捕獲の条件、$|R|=3\cdot2^n-n-10$、型付きの下界、上界 $O(n^2)$、$n=2$ の退化を確認した。
  - 独立の有限検査は $n=3,4,5$ で `tools/check_two_marks.py` と完全に一致した。
- **Algorithm 3**：
  - 安定時の下界、8 演算のガード付き SPP、二つの順序での最小の代表（$n=2,3,4$、全 120 順序で独立検査）、ブール結合の SPP の不存在（全 $n\ge20$）はいずれも OK。
  - 文言の範囲について GAP が 3 件あった。

## 指摘と対応

| id | 指摘 | 対応（英日） |
|---|---|---|
| 2.1a | 「terminal blocks of length at least 1」は、各ブロックの長さの下限と読める。そう読むと、中央のブロックが空の $S\to\Lfl ee\Rfl$ が候補にならない。原典の $s$ は上限 | 「a bound $s\ge1$ on the length of each terminal block (blocks may be empty)」に直した |
| 2.2d | (d$^{\dagger\prime}$) の適用で、余分な語を挟む履歴では、保証された語の集合そのものに長い語があるとは言えない | 履歴を限定した：$D=\{d\}$、初期の履歴 $(d)$、その後の各ブロックは保証された $D'$、$t$、$D''$ だけをこの順に選ぶ。さらに括弧書きで「他の語を挟むなら、長い語があると言えるのは累積したデータだけ」を加えた |
| 2.3b | 「The extended operations are needed for this」を「短い最初のデータからの同定に必要」と読むと偽になる。$H_n$ は型なしの 2-文脈の提示を持つ | 「Short atoms need the extended operations」に限定した。さらに、$\Omega=\{\cap\}$ でも定理 6.8 の後の 2-文脈の提示のような長い原子による同定は排除しない、と明記した |

ChatGPT の判定に同意し、修正はすべて採用した。英語版は 31 頁のまま。
