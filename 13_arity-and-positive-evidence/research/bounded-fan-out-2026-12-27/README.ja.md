# 二穴条件のもとでのファンアウトとランクの上界（本文から外した結果）

2026年12月27日、論文を簡潔にするため、命題8.3（その前は5.7）を本文から外した。主定理の証明には使わない。誤りが見つかったからではない。

- [en.tex](en.tex)、[ja.tex](ja.tex)：外した時点の本文。本文のマクロとラベル（`th:test`、`sec:growth`、`def:mcfg` など）を使うので、単独では組めない。
- 主張：`L∈Sub_2(s)` について、MCFG をもつこと、すべての形 `Π` で `N_Π(L)` が半線形であること、ファンアウト `F_s=8⌊(k_s+1)/2⌋−2` 以下でランク二以下の MCFG をもつことは同値である。
- 必要な文献：R. J. Parikh, On context-free languages, J. ACM 13 (1966), 570–581。M.-C. Ho, The word problem of Z^n is a multiple context-free language, Groups Complexity Cryptology 10 (2018), 9–15, doi:10.1515/gcc-2018-0003。
- 状態：証明は Claude が書き、Claude が点検しただけである。独立した検算と Lean は未実施。
