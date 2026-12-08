import P10.EmitterMaterialization

namespace P10.Reconstruction
open scoped BigOperators

def endAddresses (start : Nat) : List Nat → List Nat
  | [] => []
  | size::tail => (start+size-1) :: endAddresses (start+size) tail

theorem emitBatch_endAddresses
    (fs : List (OccurrenceEmission → OccurrenceEmission)) (sizes : List Nat)
    (h : List.Forall₂ (fun fn m => ∀ s : OccurrenceEmission, (fn s).next = s.next + m) fs sizes)
    (e : OccurrenceEmission) :
    (emitBatch fs e).2 = endAddresses e.next sizes := by
  induction h generalizing e with
  | nil => rfl
  | @cons fn m fs sizes hf _ ih =>
    simp only [emitBatch,endAddresses,ih,hf]

theorem endAddresses_length (start : Nat) (sizes : List Nat) :
    (endAddresses start sizes).length = sizes.length := by
  induction sizes generalizing start with
  | nil => rfl
  | cons x xs ih => simp [endAddresses,ih]

theorem endAddresses_get (start : Nat) (sizes : List Nat) (i : Nat)
    (hi : i < sizes.length) :
    (endAddresses start sizes)[i]'(by simpa [endAddresses_length]) =
      start + (sizes.take (i+1)).sum - 1 := by
  induction sizes generalizing start i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [endAddresses]
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simpa [endAddresses,Nat.add_assoc] using ih (start+x) i hi'

theorem emitTerm_rootRow {S : Signature.{0}} (label : S.Symbol → Nat)
    (f : S.Symbol) (cs : Fin (S.arity f) → Term S) (e : OccurrenceEmission) :
    (emitTerm label (.node f cs) e).rows.head? =
      some ⟨label f,endAddresses e.next (List.ofFn (fun i => (cs i).nodes))⟩ := by
  let fs := List.ofFn (fun i => emitTerm label (cs i))
  let sizes := List.ofFn (fun i => (cs i).nodes)
  have h : List.Forall₂ (fun fn m => ∀ s : OccurrenceEmission, (fn s).next = s.next + m) fs sizes := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [fs,sizes],fun i hi hj s => ?_⟩
    simpa only [fs,sizes,List.get_eq_getElem,List.getElem_ofFn] using
      (emitTerm_meter label (cs ⟨i,by simpa [fs] using hi⟩) s).1
  rw [emitTerm]
  change some (⟨label f,(emitBatch fs e).2⟩ : RawTreeRow) = some ⟨label f,endAddresses e.next sizes⟩
  rw [emitBatch_endAddresses fs sizes h e]

end P10.Reconstruction
