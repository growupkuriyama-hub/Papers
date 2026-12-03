import KuriyamaMathlib.CFG.RestrictedWeightBound

/-! Extend the constant-weight pumping bound to whole mixed RHS
realizations. Unlike a bound on the individual categories globally,
this only needs invariance on the restricted realizations of the RHS. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

theorem rhs_weight_bound_of_restricted_invariant [Fintype N]
    (R : MixedRules N α) (ρ : Nat)
    (hρ : ∀ A rhs, R A rhs → rhs.length≤ρ)
    (weight : α → Nat) (hweight : ∀ a, weight a≤1)
    (allowed : α → Prop)
    (rhs : List (MixedSymbol N α)) (w : Word α)
    (hw : RhsRealizes (LeastClosedLanguage R) rhs w)
    (ha : ∀ a∈w, allowed a)
    (hinv : ∀ x, RhsRealizes (LeastClosedLanguage R) rhs x →
      (∀ a∈x, allowed a) → wordWeight weight x=wordWeight weight w) :
    wordWeight weight w≤rhs.length*(max ρ 1)^(Fintype.card N) := by
  let B := (max ρ 1)^(Fintype.card N)
  have hB : 1≤B := pow_pos (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right ρ 1)) _
  change wordWeight weight w≤rhs.length*B
  induction rhs generalizing w with
  | nil =>
    have he : w=[] := hw
    subst w
    simp
  | cons s rhs ih =>
    cases s with
    | inr a =>
      obtain ⟨v,rfl,hv⟩ := hw
      have haa := ha a (by simp)
      have hav : ∀ t∈v, allowed t := fun t ht => ha t (List.mem_cons_of_mem _ ht)
      have hinv' : ∀ x, RhsRealizes (LeastClosedLanguage R) rhs x →
          (∀ t∈x, allowed t) → wordWeight weight x=wordWeight weight v := by
        intro x hx hax
        have hh := hinv (a::x) ⟨x,rfl,hx⟩ (fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht
          · exact haa
          · exact hax t ht)
        simp only [wordWeight_cons] at hh
        omega
      have hb := ih v hv hav hinv'
      have hh := hweight a
      simp only [wordWeight_cons,List.length_cons,Nat.succ_mul]
      omega
    | inl A =>
      obtain ⟨x,y,rfl,hx,hy⟩ := hw
      have hax : ∀ t∈x, allowed t := fun t ht => ha t (List.mem_append.mpr (Or.inl ht))
      have hay : ∀ t∈y, allowed t := fun t ht => ha t (List.mem_append.mpr (Or.inr ht))
      have hhead : ∀ z∈LeastClosedLanguage R A, (∀ t∈z, allowed t) →
          wordWeight weight z=wordWeight weight x := by
        intro z hz haz
        have hh := hinv (z++y) ⟨z,y,rfl,hz,hy⟩ (fun t ht => by
          rcases List.mem_append.mp ht with ht | ht
          · exact haz t ht
          · exact hay t ht)
        simp only [wordWeight_append] at hh
        omega
      have htail : ∀ z, RhsRealizes (LeastClosedLanguage R) rhs z →
          (∀ t∈z, allowed t) → wordWeight weight z=wordWeight weight y := by
        intro z hz haz
        have hh := hinv (x++z) ⟨x,z,rfl,hx,hz⟩ (fun t ht => by
          rcases List.mem_append.mp ht with ht | ht
          · exact hax t ht
          · exact haz t ht)
        simp only [wordWeight_append] at hh
        omega
      have hb : wordWeight weight x≤B :=
        weight_bound_of_restricted_invariant R A ρ hρ weight hweight
          allowed (wordWeight weight x) hhead x hx hax
      have hc := ih y hy hay htail
      simp only [wordWeight_append,List.length_cons,Nat.succ_mul]
      omega

end KuriyamaMathlib
