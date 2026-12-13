import P13.DiagonalTypedHeight
import P13.DiagonalSpacing
import P13.DiagonalCollect
import P13.DiagonalShortBatches

open P13.OneHole P11.FixedTyping

-- At least two of these four actual intervals remain when
-- cutting at six copies, and the width-seven interval cannot remain.
example : ∃ ys : List ℕ, ys.Sublist [1,2,2,7] ∧ 2≤ys.length ∧ 7∉ys := by
  obtain ⟨ys,hSub,hLen,h⟩ := retain_short_half id [1,2,2,7] 3 (by decide) (by decide)
  have hSize : 2≤ys.length := by
    simp only [List.length_cons,List.length_nil] at hLen
    omega
  refine ⟨ys,hSub,hSize,?_⟩
  intro hh
  have hbad := h 7 hh
  exact (by decide : ¬7≤6) hbad

#check @DiagonalTypedHeight.shortest_typed_parse
#check @guarded_site_commutes
#check @collected_type_of_strict_graft
#check @collect_batch
