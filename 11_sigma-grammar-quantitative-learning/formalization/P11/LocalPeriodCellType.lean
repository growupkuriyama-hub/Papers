import P11.LocalPeriodSamePhase
import P11.CFGSuperSeed

/-! Algebra of the cell-shortening step. In the corner monoid the
unchanged cell has type 1 (the original idempotent). Exactly r chosen
cells of the same proposed type therefore contribute its rth power. -/

namespace P11.FixedTyping.LocalPeriod

open FreeMonoid

section Repeated

variable {M : Type*} [Monoid M] [DecidableEq M]

def selectedCells (t : M) : ℕ → List M → List (Bool × M)
  | _, [] => []
  | 0, _::xs => (false,1)::selectedCells t 0 xs
  | r+1, x::xs =>
    if x=t then (true,x)::selectedCells t r xs
    else (false,1)::selectedCells t (r+1) xs

/-- The mask uses only copies of the chosen type. The other cells
retain the identity of the corner, including after the quota is met. -/
theorem selectedCells_spec (t : M) (r : ℕ) (xs : List M) :
    (selectedCells t r xs).length=xs.length ∧
    (selectedCells t r xs).countP Prod.fst=min r (xs.count t) ∧
    ((selectedCells t r xs).map Prod.snd).prod=t^(min r (xs.count t)) := by
  induction xs generalizing r with
  | nil => simp [selectedCells]
  | cons x xs ih =>
    cases r with
    | zero =>
      obtain ⟨h₁,h₂,h₃⟩ := ih 0
      simp [selectedCells,h₁,h₂,h₃]
    | succ r =>
      by_cases hx : x=t
      · subst x
        obtain ⟨h₁,h₂,h₃⟩ := ih r
        have hm : min (r+1) (xs.count t+1)=min r (xs.count t)+1 := by omega
        simp only [selectedCells,if_true,List.length_cons,List.countP_cons,List.count_cons_self,
          List.map_cons,List.prod_cons,h₁,h₂,h₃,hm]
        simp [pow_succ']
      · obtain ⟨h₁,h₂,h₃⟩ := ih (r+1)
        simp [selectedCells,hx,h₁,h₂,h₃,List.count_cons_of_ne hx]

/-- The quantitative pigeonhole step in the monoid of the idempotent
corner. The theorem exposes the actual mask, not only the product. -/
theorem repeated_idempotent_cells [Fintype M] (r : ℕ) (hr : 0<r)
    (hid : ∀ x : M, x^r*x^r=x^r) (xs : List M)
    (hxs : r*Fintype.card M≤xs.length) :
    ∃ t : M, (selectedCells t r xs).length=xs.length ∧
      (selectedCells t r xs).countP Prod.fst=r ∧
      ((selectedCells t r xs).map Prod.snd).prod=t^r ∧ t^r*t^r=t^r := by
  have hp : 0 < Fintype.card M := Fintype.card_pos
  have hlt := (Nat.mul_lt_mul_of_pos_right (show r-1<r by omega) hp).trans_le hxs
  obtain ⟨t,ht⟩ := BinaryCFG.some_label_repeated xs r hlt
  have h := selectedCells_spec t r xs
  rw [min_eq_left ht] at h
  exact ⟨t,h.1,h.2.1,h.2.2,hid t⟩

end Repeated

open BinaryCFG

/-- A strictly shorter interval obtained inside a shortest typed
derivation cannot keep any transient idempotent which absorbs the
original one. Both replacement words are nonempty; the arbitrary
fixed exterior is kept only as a literal context. -/
theorem shorter_idempotent_in_minimal {S N : Type*} [Semigroup S]
    {G : BinaryCFG N A} {X : N} (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (hF : FibreCondition K s) (onto : Function.Surjective s)
    {p q : Parse G X} (hP : p.typedShortest (extendTyping s))
    (hshort : q.yield.length < p.yield.length) {u v : PosWord A} {l r : FreeMonoid A}
    (hu : ofList p.yield=l*u.val*r) (hv : ofList q.yield=l*v.val*r)
    (he : s u * s u = s u) (hk : s v * s v = s v) (hke : s v * s u = s v) :
    s v ∈ K.carrier := by
  by_contra hn
  have hsame := hF.idempotent_unique onto he hk hn hke
  have hσ : extendTyping s (ofList q.yield)=extendTyping s (ofList p.yield) := by
    simp only [hu,hv,map_mul,extendTyping_pos,hsame]
  exact (Nat.not_le_of_gt hshort) (hP q hσ)

end P11.FixedTyping.LocalPeriod
