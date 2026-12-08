import P10.SwitchSets
import P10.FiniteNonleaf

namespace P10

section
variable {S : Signature.{0}} {A : Type} [Fintype A] [DecidableEq A]

abbrev SwitchSummary (A : Type) := A × Finset A

def switchSummaryCombine (a : Algebra S A) (f : S.Symbol)
    (s : Fin (S.arity f) → SwitchSummary A) : SwitchSummary A :=
  (a.op f (fun i => (s i).1),
    (((Finset.univ : Finset (Fin (S.arity f) → A)).filter
      (fun v => (∀ i, v i ∈ insert (s i).1 (s i).2) ∧ ∃ i, v i ∈ (s i).2))).image (a.op f))

noncomputable def LinearContext.switchSummary {H : Type} (c : LinearContext S H)
    (a : Algebra S A) (p p' : H → A) : SwitchSummary A :=
  open Classical in
  (c.value a p, Finset.univ.filter (fun q =>
    ∃ u : H → Bool, (∃ i, u i = true) ∧ c.boolValue a p p' u = q))

omit [DecidableEq A] in
theorem LinearContext.mem_switchSummary {H : Type} (c : LinearContext S H)
    (a : Algebra S A) (p p' : H → A) (x : A) :
    x ∈ (c.switchSummary a p p').2 ↔
      ∃ u : H → Bool, (∃ i, u i = true) ∧ c.boolValue a p p' u = x := by
  classical
  simp [LinearContext.switchSummary]

omit [DecidableEq A] in
theorem LinearContext.boolSensitive_iff_summary {H : Type} (c : LinearContext S H)
    (a : Algebra S A) (p p' : H → A) :
    c.BoolSensitive a p p' ↔ (c.switchSummary a p p').1 ∉ (c.switchSummary a p p').2 := by
  rw [LinearContext.mem_switchSummary]
  constructor
  · rintro h ⟨u,⟨i,hi⟩,he⟩
    have hv := congrFun (h u he) i
    rw [hi] at hv
    contradiction
  · intro h u hu
    funext i
    cases hi : u i
    · rfl
    · exact False.elim (h ⟨u,⟨i,hi⟩,hu⟩)

omit [Fintype A] [DecidableEq A] in
theorem LinearContext.full_iff_boolSensitive {H : Type} [Fintype H] [DecidableEq H]
    (c : LinearContext S H) (a : Algebra S A) (p p' : H → A) :
    FullySensitive a c p p' ↔ c.BoolSensitive a p p' := by
  constructor
  · exact c.boolSensitive_of_full a p p'
  · intro h U hU hbad
    let u := fun i => decide (i ∈ U)
    have he : c.boolValue a p p' u = c.value a p := by
      simpa [u,LinearContext.boolValue,switchAt] using hbad
    obtain ⟨i,hi⟩ := hU
    have h0 := congrFun (h u he) i
    simp [u,hi] at h0

omit [DecidableEq A] in
theorem LinearContext.switchSummary_ground (a : Algebra S A) (t : Term S)
    (p p' : PEmpty → A) :
    (LinearContext.ground t).switchSummary a p p' = (t.eval a,∅) := by
  apply Prod.ext
  · rfl
  · ext x
    simp only [LinearContext.mem_switchSummary,Finset.not_mem_empty,iff_false]
    rintro ⟨u,⟨i,hi⟩,_⟩
    exact PEmpty.elim i

omit [DecidableEq A] in
theorem LinearContext.switchSummary_hole (a : Algebra S A) (p p' : PUnit → A) :
    LinearContext.hole.switchSummary a p p' = (p PUnit.unit,{p' PUnit.unit}) := by
  apply Prod.ext
  · rfl
  · ext x
    rw [LinearContext.mem_switchSummary]
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨u,⟨⟨⟩,hi⟩,he⟩
      simpa [LinearContext.boolValue,LinearContext.value,hi,eq_comm] using he
    · rintro rfl
      exact ⟨fun _ => true,⟨PUnit.unit,rfl⟩,rfl⟩

theorem LinearContext.switchSummary_fork (a : Algebra S A) (f : S.Symbol)
    {H : Fin (S.arity f) → Type} (cs : ∀ i, LinearContext S (H i))
    (p p' : Sigma H → A) :
    (LinearContext.fork f cs).switchSummary a p p' =
      switchSummaryCombine a f
        (fun i => (cs i).switchSummary a (fun j => p ⟨i,j⟩) (fun j => p' ⟨i,j⟩)) := by
  classical
  let s := fun i => (cs i).switchSummary a (fun j => p ⟨i,j⟩) (fun j => p' ⟨i,j⟩)
  apply Prod.ext
  · rfl
  · ext x
    change x ∈ ((LinearContext.fork f cs).switchSummary a p p').2 ↔
      x ∈ (switchSummaryCombine a f s).2
    rw [LinearContext.mem_switchSummary]
    simp only [switchSummaryCombine,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_insert]
    constructor
    · rintro ⟨u,⟨⟨i,j⟩,hij⟩,hu⟩
      let v := fun i => (cs i).boolValue a (fun j => p ⟨i,j⟩) (fun j => p' ⟨i,j⟩)
        (fun j => u ⟨i,j⟩)
      refine ⟨v,⟨?_,⟨i,?_⟩⟩,hu⟩
      · intro k
        by_cases hx : ∃ j, u ⟨k,j⟩ = true
        · exact Or.inr ((LinearContext.mem_switchSummary _ _ _ _ _).mpr ⟨_,hx,rfl⟩)
        · apply Or.inl
          have h0 : (fun j => u ⟨k,j⟩) = fun _ => false := by
            funext j
            cases hj : u ⟨k,j⟩
            · rfl
            · exact (hx ⟨j,hj⟩).elim
          exact ((congrArg ((cs k).boolValue a _ _) h0).trans ((cs k).boolValue_false a _ _))
      · exact (LinearContext.mem_switchSummary _ _ _ _ _).mpr ⟨_,⟨j,hij⟩,rfl⟩
    · rintro ⟨v,⟨hv,⟨i,hi⟩⟩,he⟩
      have hex (k) : ∃ u : H k → Bool,
          ((cs k).boolValue a (fun j => p ⟨k,j⟩) (fun j => p' ⟨k,j⟩) u = v k) ∧
          (k = i → ∃ j, u j = true) := by
        by_cases hki : k = i
        · subst k
          obtain ⟨u,hh,he⟩ := (LinearContext.mem_switchSummary _ _ _ _ _).mp hi
          exact ⟨u,he,fun _ => hh⟩
        · rcases hv k with h | h
          · exact ⟨fun _ => false,((cs k).boolValue_false a _ _).trans h.symm,
              fun hk => (hki hk).elim⟩
          · obtain ⟨u,hh,he⟩ := (LinearContext.mem_switchSummary _ _ _ _ _).mp h
            exact ⟨u,he,fun _ => hh⟩
      choose u hvu using hex
      obtain ⟨j,hj⟩ := (hvu i).2 rfl
      refine ⟨fun x => u x.1 x.2,⟨⟨i,j⟩,hj⟩,?_⟩
      rw [LinearContext.boolValue_fork]
      exact (congrArg (a.op f) (funext fun k => (hvu k).1)).trans he

end
end P10
