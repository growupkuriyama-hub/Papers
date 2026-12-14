# Checkpoint 139: physical table-length arithmetic and shape comparison

Target: stage-4 manuscript `606e14b5`. Proposition 9.2 remains partial.

- `aligned_product_first` is a fixed physical repeated-addition
  call. The return has both aligned heads and the exact new
  accumulator, and all columns other than the documented scratch
  counter and destination are unchanged. A tape smoke test checks
  two-row arithmetic and a preserved addend and input head.
- `staged_product_first` copies one argument into scratch, and
  `footer_products_first` computes the table stride `m*w` and the
  expected raw payload length `n*(m*w)` in their actual columns.
  It preserves the three received dimensions.
- `sum_plan_first` and `exact_sum_value` implement the short
  sequence of additions including three unit carries. The real
  `shape_check_first` computes and compares
  `n*(m*w)+n+m+w+3` to the full input length in column zero.
  The result bit is tied to numerical equality, proved by
  injectivity of equal-width binary columns.

- `blank_shape_first` links this arithmetic directly to the
  blank-start footer reader. For every encoded footer, including
  one whose declared shape is wrong, a bounded physical trace
  returns the comparison bit. It reports equality exactly
  when the actual payload length is `n*(m*w)`. The
  `footer_arithmetic_fits` proof bounds the intermediates
  even on a wrongly shaped footer.

Do not infer that the mere length test validates all dimensions
or checks the range of table entries. Remaining work includes
the checks needed by the concrete bank geometry, population of
the fixed auxiliary registers (especially vertex count and
layer fuel), and the physical input adapter that must keep the
metadata outside the simulated table. The clean bank and exact
prepared acceptance proofs are already available.
