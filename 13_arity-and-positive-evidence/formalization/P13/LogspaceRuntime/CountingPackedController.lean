import P13.LogspaceRuntime.CountingMachineLayout

/-! Execute directly on finite, fixed-shape registers. Malformed states
reject; the round-trip law implies that honest executions cannot encounter
this extra rejection case. -/
namespace P11.FixedTyping.LabelledGraph.Stream.Machine

open P11.Complexity.IndexedMachine

variable {Q A : Type*} [DecidableEq Q]

private def decFrame {S I : Type*} {p : S → Prop} {q : S → I → Prop}
    (hp : DecidablePred p) (hq : ∀ s, DecidablePred (q s)) : DecidablePred (frameInv p q)
  | .inl s => hp s
  | .inr (s,i) =>
    letI := hp s
    letI := hq s i
    inferInstanceAs (Decidable (p s ∧ q s i))

private def decScan (n : ℕ) : DecidablePred (scanInv (Q:=Q) n) :=
  decFrame (fun s => inferInstanceAs (Decidable (s.1+s.2.1≤n)))
    (fun _ s => inferInstanceAs (Decidable (s.2.2≤n)))

private def decRound (n : ℕ) : DecidablePred (roundInv (Q:=Q) n) :=
  decFrame (fun s => inferInstanceAs (Decidable (s.1+s.2≤n))) (fun _ s => decScan n s.2)

private def decLayer (n : ℕ) : DecidablePred (layerInv (Q:=Q) n) :=
  decFrame (fun s => inferInstanceAs (Decidable (s.1+s.2.1≤n ∧ s.2.2≤n))) (fun _ s =>
    letI := decRound n s.2
    inferInstanceAs (Decidable ((s.1.1≤n ∧ s.1.2≤n) ∧ roundInv n s.2)))

instance (n : ℕ) : DecidablePred (nonreachInv (Q:=Q) n)
  | .inl s => decLayer n s
  | .inr (c,s) =>
    letI := decScan n s
    inferInstanceAs (Decidable (c≤n ∧ scanInv n s))

def layoutCode (d : Q → A → Q) (vertex : ℕ → Q) (s z : Q) (depth n : ℕ)
    (edge : Q → Q → Bool) (hd : depth≤n) : Code (Layout n Q) (Choice A) Unit := fun f a =>
  if h : nonreachInv n (unpackControl f) then
    (boundedCode d vertex s z depth n edge hd ⟨unpackControl f,h⟩ a).map
      (Sum.map (packControl n) id)
  else none

theorem layout_step (d : Q → A → Q) (vertex : ℕ → Q) (s z : Q) (depth n : ℕ)
    (edge : Q → Q → Bool) (hd : depth≤n) (f : {f : Control Q // nonreachInv n f}) (a : Choice A) :
    layoutCode d vertex s z depth n edge hd (packControl n f) a =
      (boundedCode d vertex s z depth n edge hd f a).map (Sum.map (packControl n) id) := by
  unfold layoutCode
  have he := control_roundtrip f
  have h : nonreachInv n (unpackControl (packControl n f)) := he.symm ▸ f.property
  rw [dif_pos h]
  have hh : (⟨unpackControl (packControl n f),h⟩ : {f : Control Q // nonreachInv n f}) = f :=
    Subtype.ext he
  rw [hh]

theorem layout_replay (d : Q → A → Q) (vertex : ℕ → Q) (s z : Q) (depth n : ℕ)
    (edge : Q → Q → Bool) (hd : depth≤n) (as : List (Choice A))
    (f : {f : Control Q // nonreachInv n f}) :
    replay (layoutCode d vertex s z depth n edge hd) as (packControl n f) =
      replay (boundedCode d vertex s z depth n edge hd) as f := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih =>
    simp only [replay,layout_step]
    cases h : boundedCode d vertex s z depth n edge hd f a with
    | none => rfl
    | some v =>
      cases v with
      | inr v => rfl
      | inl t => exact ih t

theorem layout_ordinal_run_iff {n : ℕ} (d : Fin n → A → Fin n) (s z : Fin n)
    (edge : Fin n → Fin n → Bool) (he : ∀ x y, edge x y=true ↔ HasArc d x y) :
    Run (layoutCode d (ordinalVertex s) s z (n-1) n edge (Nat.sub_le n 1))
      (packControl n (start n (n-1) (Nat.zero_lt_of_lt s.isLt) (Nat.sub_le n 1))) () ↔
    ¬ Reach d s z := by
  rw [←bounded_ordinal_run_iff d s z edge he]
  simp only [run_iff_replay,layout_replay]

end P11.FixedTyping.LabelledGraph.Stream.Machine

namespace P11.Complexity.WorkTape

open P11.FixedTyping.LabelledGraph
open Stream.Machine

theorem not_accepts_iff_layout_run {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool) :
    let v := size q n k
    let s := first q c n k M
    let z := last q n k
    IndexedMachine.Run (layoutCode (packedOrdinalStep M input) (ordinalVertex s) s z
      (v-1) v (packedArcBit M input) (Nat.sub_le v 1))
      (packControl v (Stream.Machine.start v (v-1) (Nat.zero_lt_of_lt s.isLt) (Nat.sub_le v 1))) () ↔
    ¬ Accepts M input k := by
  dsimp only
  rw [layout_ordinal_run_iff _ _ _ _ (packedArcBit_iff M input)]
  have he : packedOrdinalStep (k:=k) M input = ordinalStep (k:=k) M input :=
    funext (fun p => funext (fun a => packedOrdinalStep_eq M input p a))
  rw [he,ordinal_accepts]

end P11.Complexity.WorkTape
