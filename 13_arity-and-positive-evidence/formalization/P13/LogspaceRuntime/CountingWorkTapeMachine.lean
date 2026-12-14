import P13.LogspaceRuntime.CountingExecutionMachine

/-! The counting machine on the *actual* ordinal graph of a bounded
work-tape program. The graph is accessed through the packed local
read-only transition evaluator, not materialized as an input matrix. -/
namespace P11.FixedTyping.LabelledGraph.Stream.Machine

def ordinalVertex {n : ℕ} (fallback : Fin n) (i : ℕ) : Fin n :=
  if h : i<n then ⟨i,h⟩ else fallback

theorem ordinal_nodup {n : ℕ} (s : Fin n) :
    (down (ordinalVertex s) n).Nodup := by
  apply nodup_down
  intro i j hi hj h
  simpa [ordinalVertex,hi,hj] using congrArg Fin.val h

theorem ordinal_mem {n : ℕ} (s z : Fin n) :
    z ∈ down (ordinalVertex s) n :=
  (mem_down _ _ _).mpr ⟨z.val,z.isLt,by simp [ordinalVertex,z.isLt]⟩

theorem ordinal_run_iff_reach {n : ℕ} {A : Type*} (d : Fin n → A → Fin n) (s z : Fin n)
    (edge : Fin n → Fin n → Bool) (he : ∀ x y, edge x y=true ↔ HasArc d x y) :
    P11.Complexity.IndexedMachine.Run (nonreachCode d (ordinalVertex s) s z n (n-1) edge)
      (.inl (.inl (n-1,0,1))) () ↔ ¬ Reach d s z := by
  rw [nonreach_run_iff d (ordinalVertex s) s z n (n-1) edge he (ordinal_nodup s) (ordinal_mem s)]
  rw [walk_spec,reach_iff_short,Fintype.card_fin]
  have hn := s.isLt
  simp only [Nat.le_sub_one_iff_lt (by omega : 0<n)]
  rfl

end P11.FixedTyping.LabelledGraph.Stream.Machine

namespace P11.Complexity.WorkTape

open P11.FixedTyping.LabelledGraph
open Stream.Machine

theorem not_accepts_iff_machine_run {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool) :
    let v := size q n k
    let s := first q c n k M
    let z := last q n k
    IndexedMachine.Run (nonreachCode (packedOrdinalStep M input) (ordinalVertex s) s z
      v (v-1) (packedArcBit M input)) (.inl (.inl (v-1,0,1))) () ↔ ¬ Accepts M input k := by
  dsimp only
  rw [ordinal_run_iff_reach _ _ _ _ (packedArcBit_iff M input)]
  have he : packedOrdinalStep (k:=k) M input = ordinalStep (k:=k) M input :=
    funext (fun p => funext (fun a => packedOrdinalStep_eq M input p a))
  rw [he,ordinal_accepts]

end P11.Complexity.WorkTape
