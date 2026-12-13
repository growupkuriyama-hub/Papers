import P13.DiagonalBatchContext
import P13.DiagonalBatchLength
import P13.DiagonalBatchSelection

open P13.OneHole

-- With two used starts per full batch and uneven available space,
-- use actual cuts and keep the two unused boundary positions.
private def q (i : ℕ) : ℕ := 10*i

example : batchHi q 2 3 0≤batchLo q 2 3 1 :=
  full_batch_disjoint q (N:=12) (by decide) (by intro i _; simp [q]; omega)
    (by decide) (by decide)

-- The sum of reduced gaps telescopes with the original positions.
example : q 1+2*3+((batchDistances q 1 2).map (·-3)).sum=q 3 :=
  batch_length_identity q 1 3 2 (by intro i _; simp [q]; omega)

#check @literal_batch_replay
#check @batch_code
#check @BatchCode.short_context_before_virtual
#check @retain_bounded_batches
