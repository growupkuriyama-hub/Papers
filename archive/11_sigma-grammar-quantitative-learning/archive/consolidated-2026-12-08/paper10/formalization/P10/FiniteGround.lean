import P10.FiniteReachability
import P10.Trees

namespace P10

section
variable {A : Type} [DecidableEq A]

def inflationStage (step : Finset A → Finset A) (start : Finset A) : Nat → Finset A
  | 0 => start
  | n+1 => step (inflationStage step start n)

omit [DecidableEq A] in
theorem inflationStage_card (step : Finset A → Finset A) (start : Finset A)
    (hs : ∀ s, s ⊆ step s) (n : Nat)
    (h : inflationStage step start n ≠ inflationStage step start (n+1)) :
    n ≤ (inflationStage step start n).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : inflationStage step start n ≠ inflationStage step start (n+1) := by
      intro e
      exact h (congrArg step e)
    exact lt_of_le_of_lt (ih hp) (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs _,hp⟩))

omit [DecidableEq A] in
theorem inflationStage_fixed [Fintype A] (step : Finset A → Finset A) (start : Finset A)
    (hs : ∀ s, s ⊆ step s) :
    inflationStage step start (Fintype.card A) = inflationStage step start (Fintype.card A+1) := by
  by_contra h
  have h₁ := inflationStage_card step start hs _ h
  have h₂ := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs _,h⟩)
  have h₃ := Finset.card_le_card (Finset.subset_univ (inflationStage step start (Fintype.card A+1)))
  simp only [Finset.card_univ] at h₃
  change (inflationStage step start (Fintype.card A)).card <
    (inflationStage step start (Fintype.card A+1)).card at h₂
  omega

variable {S : Signature.{0}} [Fintype S.Symbol] [Fintype A]

def operationValues (a : Algebra S A) (s : Finset A) : Finset A :=
  (Finset.univ : Finset S.Symbol).biUnion fun f =>
    ((Finset.univ : Finset (Fin (S.arity f) → A)).filter (fun v => ∀ i, v i ∈ s)).image (a.op f)

theorem mem_operationValues (a : Algebra S A) (s : Finset A) (x : A) :
    x ∈ operationValues a s ↔ ∃ f v, (∀ i, v i ∈ s) ∧ a.op f v = x := by
  simp [operationValues]

def finiteGround (a : Algebra S A) : Finset A :=
  inflationStage (fun s => s ∪ operationValues a s) ∅ (Fintype.card A)

theorem finiteGround_sound_at (a : Algebra S A) (n : Nat) (x : A)
    (hx : x ∈ inflationStage (fun s => s ∪ operationValues a s) ∅ n) :
    ∃ t : Term S, t.eval a = x := by
  induction n generalizing x with
  | zero => exact (Finset.not_mem_empty _ hx).elim
  | succ n ih =>
    rcases Finset.mem_union.mp hx with h | h
    · exact ih x h
    · obtain ⟨f,v,hv,rfl⟩ := (mem_operationValues _ _ _).mp h
      choose t ht using fun i => ih (v i) (hv i)
      exact ⟨.node f t,congrArg (a.op f) (funext ht)⟩

theorem mem_finiteGround (a : Algebra S A) (x : A) :
    x ∈ finiteGround a ↔ ∃ t : Term S, t.eval a = x := by
  constructor
  · exact finiteGround_sound_at a _ x
  · rintro ⟨t,rfl⟩
    induction t with
    | node f cs ih =>
      unfold finiteGround at *
      rw [inflationStage_fixed (fun s => s ∪ operationValues a s) ∅
        (fun _ => Finset.subset_union_left)]
      exact Finset.mem_union_right _ ((mem_operationValues _ _ _).mpr ⟨f,_,ih,rfl⟩)

end
end P10
