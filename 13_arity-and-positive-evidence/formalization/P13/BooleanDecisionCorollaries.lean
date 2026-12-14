import P13.BooleanDecision

namespace P13.BooleanComparison
open P11.FixedTyping P13.Lower P13.Parikh
open P13.MCFG.TupleLearning.NativeLearner

variable {A : Type} {N S : Bool→Type*}
variable [Fintype A] [DecidableEq A]
variable [∀ i,Fintype (N i)] [∀ i,DecidableEq (N i)]
variable [∀ i,Semigroup (S i)] [∀ i,Fintype (S i)] [∀ i,DecidableEq (S i)]
variable (s : ∀ i,PosWord A→ₙ* S i) (letters : List A) (all : ∀ a,a∈letters)
variable (G : ∀ i,CountedMCFG A (N i)) (ls : ∀ i,Roster (N i) A) (e : Bool→Bool)
variable (h : ∀ i,SubTwo (withEmpty (G i).lang (e i)) (s i))

include all h in
theorem inclusion_decision :
    (!existsCombination s letters G ls e (fun b => b false && !b true))=true ↔
      withEmpty (G false).lang (e false)⊆withEmpty (G true).lang (e true) := by
  classical
  rw [boolean_empty_exact s letters all G ls e _ h]
  constructor
  · intro hNot w hw
    by_contra hn
    let b (i : Bool) := decide (w∈withEmpty (G i).lang (e i))
    exact hNot ⟨w,b,fun i => by simp [b],by simp [b,hw,hn]⟩
  · rintro hInc ⟨w,b,hV,hT⟩
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hT
    exact Bool.false_ne_true (hT.2.symm.trans ((hV true).mpr (hInc ((hV false).mp hT.1))))

include all h in
theorem equivalence_decision :
    (!existsCombination s letters G ls e (fun b => b false != b true))=true ↔
      withEmpty (G false).lang (e false)=withEmpty (G true).lang (e true) := by
  classical
  rw [boolean_empty_exact s letters all G ls e _ h]
  constructor
  · intro hNot
    ext w
    constructor
    · intro hw
      by_contra hn
      let b (i : Bool) := decide (w∈withEmpty (G i).lang (e i))
      exact hNot ⟨w,b,fun i => by simp [b],by simp [b,hw,hn]⟩
    · intro hw
      by_contra hn
      let b (i : Bool) := decide (w∈withEmpty (G i).lang (e i))
      exact hNot ⟨w,b,fun i => by simp [b],by simp [b,hw,hn]⟩
  · rintro hEq ⟨w,b,hV,hT⟩
    have he : b false=b true := Bool.eq_iff_iff.mpr (by rw [hV false,hV true,hEq])
    simp [he] at hT

end P13.BooleanComparison
