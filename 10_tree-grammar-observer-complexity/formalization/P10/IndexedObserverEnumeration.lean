import P10.IndexedObserverMeter
import Mathlib.Data.List.ProdSigma

namespace P10

def addressList {I : Type} {n : Nat} (addr : I ≃ Fin n) : List I :=
  List.ofFn addr.symm

@[simp] theorem mem_addressList {I : Type} {n : Nat} (addr : I ≃ Fin n) (x : I) :
    x ∈ addressList addr := List.mem_ofFn.mpr ⟨addr x,addr.symm_apply_apply x⟩

@[simp] theorem length_addressList {I : Type} {n : Nat} (addr : I ≃ Fin n) :
    (addressList addr).length = n := List.length_ofFn

section
variable {S : Signature.{0}} {A : Type} [Fintype S.Symbol] [Fintype A] [DecidableEq A]

def candidateList (M : ObserverLayout S A) : List (TwoValueCandidate S A) :=
  ((addressList M.carrier).product (addressList M.carrier)).product
    ((addressList M.symbols).flatMap fun f =>
      let js := List.ofFn (fun j : Fin (S.arity f) => j)
      let pairs := addressList (M.tuples 2)
      ((js.product js).product
        ((addressList (M.tuples (S.arity f))).product (pairs.product pairs))).map
          (fun v => ⟨f,v⟩))

omit [DecidableEq A] in
theorem mem_candidateList (M : ObserverLayout S A) (x : TwoValueCandidate S A) :
    x ∈ candidateList M := by
  rcases x with ⟨⟨p,q⟩,⟨f,⟨⟨j,k⟩,⟨v,⟨l,s⟩⟩⟩⟩⟩
  unfold candidateList
  apply List.mem_product.mpr
  refine ⟨List.mem_product.mpr ⟨mem_addressList _ _,mem_addressList _ _⟩,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨f,mem_addressList _ _,?_⟩
  apply List.mem_map.mpr
  refine ⟨_,List.mem_product.mpr ⟨List.mem_product.mpr
    ⟨List.mem_ofFn.mpr ⟨j,rfl⟩,List.mem_ofFn.mpr ⟨k,rfl⟩⟩,
    List.mem_product.mpr ⟨mem_addressList _ _,List.mem_product.mpr ⟨mem_addressList _ _,mem_addressList _ _⟩⟩⟩,rfl⟩

private theorem length_list_product {B C : Type} (l : List B) (k : List C) :
    (l.product k).length = l.length*k.length := List.length_product l k

omit [DecidableEq A] in
theorem candidateList_length (M : ObserverLayout S A) :
    (candidateList M).length = Fintype.card (TwoValueCandidate S A) := by
  rw [twoValueCandidate_card_formula]
  unfold candidateList
  simp only [length_list_product,length_addressList,List.length_flatMap,addressList,List.map_ofFn,
    Function.comp_def,List.length_map,List.length_ofFn,List.sum_ofFn]
  congr 1
  exact Equiv.sum_comp M.symbols.symm (fun f => (S.arity f*S.arity f)*
    ((Fintype.card A)^(S.arity f)*((Fintype.card A)^2*(Fintype.card A)^2)))

def arrayTwoValueSearch (a : Algebra S A) (M : ObserverLayout S A) : Bool :=
  if Fintype.card A < 2 then false
  else (candidateList M).any (fun x => @decide _ (ramCandidateDecidable a M x))

theorem arrayTwoValueSearch_eq (a : Algebra S A) (M : ObserverLayout S A) :
    arrayTwoValueSearch a M = indexedTwoValueAccepts a M := by
  unfold arrayTwoValueSearch indexedTwoValueAccepts
  split
  · rfl
  · apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    letI : Decidable (∃ x : TwoValueCandidate S A, ramCandidate a M x) :=
      @Fintype.decidableExistsFintype _ _ (ramCandidateDecidable a M) inferInstance
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨x,_,hx⟩
      exact ⟨x,@of_decide_eq_true _ (ramCandidateDecidable a M x) hx⟩
    · rintro ⟨x,hx⟩
      exact ⟨x,mem_candidateList M x,@decide_eq_true _ (ramCandidateDecidable a M x) hx⟩

/-- Complete indexed word-RAM schedule. The meter allows running every
probe, so early termination never increases it. -/
def meteredArraySearch (a : Algebra S A) (M : ObserverLayout S A) (r : Nat) : Bool × Nat :=
  (arrayTwoValueSearch a M,1+((candidateList M).map (meteredCandidateTests a M r)).sum)

theorem meteredArraySearch_spec (a : Algebra S A) (M : ObserverLayout S A)
    (r : Nat) (hr : ∀ f, S.arity f ≤ r) :
    let q := Fintype.card A
    let m := Fintype.card S.Symbol
    let Q := max 2 q
    let K := 3 + (r+3)*m*(r+1)
    let C := r+8 + 4*K + (12*(r+1))*(20*(m*r+1))
    ((meteredArraySearch a M r).1 = true ↔ existsGroundTwoValueConjunction a) ∧
    (meteredArraySearch a M r).2 ≤ (1+m*r^2*C)*Q^(2*r+14) := by
  dsimp only
  constructor
  · rw [meteredArraySearch,arrayTwoValueSearch_eq]
    exact indexedTwoValueAccepts_exact a M
  · let q := Fintype.card A
    let m := Fintype.card S.Symbol
    let e := m*(max 2 q)^r
    let t := m*r*(max 2 q)^r
    let C₁ := r+8+4*indexedSetupCost q r e t+(12*(r+1))*scatterMemoryCost (q^4) t (q^4)
    have hl (l : List (TwoValueCandidate S A)) :
        (l.map (meteredCandidateTests a M r)).sum ≤ l.length*C₁ := by
      induction l with
      | nil => simp
      | cons x xs ih =>
        have hx : meteredCandidateTests a M r x ≤ C₁ := meteredCandidateTests_bound a M r hr x
        simpa [List.length_cons,Nat.add_mul,one_mul,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add hx ih
    have h := hl (candidateList M)
    rw [candidateList_length] at h
    have hh : (meteredArraySearch a M r).2 ≤ indexedRAMWork q r e t (Fintype.card (TwoValueCandidate S A)) :=
      Nat.add_le_add_left h 1
    exact hh.trans (indexedTwoValueCertified a M r hr).2.2.2

end
end P10
