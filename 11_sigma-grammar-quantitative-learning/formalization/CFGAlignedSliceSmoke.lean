import P11.CFGSuffixSplit
import P11.CFGProductSize

namespace P11.AlignedSliceSmoke

open P11.FixedTyping P11.FixedTyping.AlignedBlocks
open P11.FixedTyping.BinaryCFG

private def G : BinaryCFG Unit Nat where
  initial := Set.univ
  terminal _ _ := True
  single _ _ := False
  pair _ _ _ := True

-- The two binary blocks straddle raw binary-rule boundaries. Both
-- deletion sides emit nothing and are suppressed in the product.
private def atom (a : Nat) : G.Parse () := .leaf (a:=a) trivial
private def join (u v : G.Parse ()) : G.Parse () := .fork trivial u v

private def raw : G.Parse () :=
  join (join (atom 0) (atom 1))
    (join (atom 2) (join (atom 3) (join (atom 4) (atom 9))))

private def codes : List (Block Nat 2) := [⟨[1,2],rfl⟩,⟨[3,4],rfl⟩]

example : FreeMonoid.ofList codes ∈ (sliceGrammar G 2 [0] [9]).lang := by
  apply (slice_language G (by decide) _).mpr
  exact ⟨by decide,⟨(),Set.mem_univ (),raw,rfl⟩⟩

-- A different suffix cannot be swallowed as if it were the right one.
example : ¬ Runs [0] [9] 2 (start [0]) [0,1,2,3,4,8] codes (stop [9]) := by
  rw [accepting_iff (by decide)]
  decide

-- A complete block is reconstructed across a left-hand buffer.
example : Runs ([] : List Nat) [9] 2 (.body [1]) [2,3,4] codes (.body []) :=
  make_body_run (by decide) _ _ _ _ (by decide) (by decide) rfl

-- The width-one suffix split keeps the unmodified prefix at an
-- arbitrary raw label and its output still has a positive derivation.
example : ∃ p : (sliceGrammar G 1 [] [4,9]).Parse (suffixCell () [4,9]),
    p.yield=singletonBlocks [0,1,2,3] := by
  exact (suffix_cell_iff G () _ _).mpr ⟨by decide,raw,rfl⟩

-- The selected contraction may start at a nonzero offset.
example : indexedSum (between 1 3) [1,1,2,4] 0 = 3 := by decide
example : indexedSum (between 0 2) [1,1,2,4] 0 % 3 ≠ 0 := by decide

end P11.AlignedSliceSmoke
