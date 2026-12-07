import P11.GrammarChart
import Mathlib.Data.Finset.Prod

namespace P11
namespace FiniteQuotient

universe u
variable {A : Type u} [DecidableEq A]
variable (U : Finset A) (rel : A → A → Prop) [DecidableRel rel]

def seedRules (a : A) : Finset (Saturation.Clause A) :=
  insert (a, ∅)
    (((U ×ˢ U).filter fun p : A × A => rel p.1 p.2 ∨ rel p.2 p.1).image
      fun p => (p.2, {p.1}))

theorem mem_from (a : A) (c : Saturation.Clause A) :
    c ∈ seedRules U rel a ↔ c = (a, ∅) ∨
      ∃ x ∈ U, ∃ y ∈ U, (rel x y ∨ rel y x) ∧ (y, {x}) = c := by
  simp only [seedRules, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product]
  constructor
  · rintro (e | ⟨⟨x,y⟩, ⟨⟨hx,hy⟩, h⟩, e⟩)
    · exact Or.inl e
    · exact Or.inr ⟨x,hx,y,hy,h,e⟩
  · rintro (e | ⟨x,hx,y,hy,h,e⟩)
    · exact Or.inl e
    · exact Or.inr ⟨(x,y),⟨⟨hx,hy⟩,h⟩,e⟩

theorem from_sound {a b : A} (hd : Saturation.Derivable (seedRules U rel a) b) :
    Relation.EqvGen rel a b := by
  induction hd with
  | rule c hc _ ih =>
    rcases (mem_from U rel a c).mp hc with rfl | ⟨x, _, y, _, h, rfl⟩
    · exact .refl a
    · have ha := ih x (Finset.mem_singleton_self x)
      apply Relation.EqvGen.trans _ _ _ ha
      exact h.elim (fun e => .rel _ _ e) (fun e => .symm _ _ (.rel _ _ e))

omit [DecidableEq A] [DecidableRel rel] in
private theorem invariant_of_eqv {Q : A → Prop}
    (step : ∀ {x y}, rel x y → (Q x ↔ Q y)) {a b : A}
    (he : Relation.EqvGen rel a b) : Q a ↔ Q b := by
  induction he with
  | rel _ _ e => exact step e
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem from_complete (all : ∀ x, x ∈ U) {a b : A} (he : Relation.EqvGen rel a b) :
    Saturation.Derivable (seedRules U rel a) b := by
  let R := seedRules U rel a
  suffices h : Saturation.Derivable R a ↔ Saturation.Derivable R b by
    exact h.mp (.rule (a, ∅) ((mem_from U rel a _).mpr (Or.inl rfl))
      (fun x hx => False.elim (Finset.not_mem_empty x hx)))
  have advance {x y} (h : rel x y ∨ rel y x) (hx : Saturation.Derivable R x) :
      Saturation.Derivable R y :=
    .rule (y, {x}) ((mem_from U rel a _).mpr (Or.inr ⟨x, all x, y, all y, h, rfl⟩))
      (by intro z hz; simpa only [Finset.mem_singleton.mp hz] using hx)
  exact invariant_of_eqv rel (fun e => ⟨advance (Or.inl e), advance (Or.inr e)⟩) he

def connected (a b : A) : Bool :=
  decide (b ∈ Saturation.chart (seedRules U rel a) U)

theorem connected_correct (all : ∀ x, x ∈ U) (a b : A) :
    connected U rel a b = true ↔ Relation.EqvGen rel a b := by
  rw [connected, decide_eq_true_eq, Saturation.chart_spec _ _ (fun c _ => all c.1)]
  exact ⟨from_sound U rel, from_complete U rel all⟩

def decideClosure (all : ∀ x, x ∈ U) (a b : A) :
    Decidable (Relation.EqvGen rel a b) :=
  decidable_of_iff _ (connected_correct U rel all a b)

end FiniteQuotient

namespace Candidates

universe u v w
variable {S : Type u} {O : S → Type v} {B : S → Type w}
variable {h : (i : S) → O i → B i} {obs : S} {ops : Set (TypedOp O B h)}
variable (C : Candidates ops obs) (D : Set (O obs)) (i : S)
variable [DecidableEq (C.Available i)] [DecidableRel (C.edge D (i := i))]

/-- The true equivalence quotient of reconstruction has decidable equality
    once its available operands and elementary edges are executable.
    This is not equality of representative syntax. -/
def decideNonterm (U : Finset (C.Available i)) (all : ∀ x, x ∈ U) :
    DecidableEq (C.Nonterm D i) := by
  letI : ∀ (a b : C.Available i), Decidable ((C.equiv D i).r a b) :=
    FiniteQuotient.decideClosure U (C.edge D) all
  exact Quotient.decidableEq (s := C.equiv D i)

end Candidates
end P11
