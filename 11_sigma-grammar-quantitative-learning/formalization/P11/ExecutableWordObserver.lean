import P11.ExecutableWordEvidence
import P11.ExecutableWordInventory
import Mathlib.Tactic.Ring

/-! The proof-level fresh-identity extension uses classical equality.
A fixed observer supplied by its letter images needs no such oracle:
the free-monoid lift computes the same type by multiplying the
letter images, in the monoid with a fresh identity. -/
namespace P11.FixedTyping.DirectWordRec

open FreeMonoid
variable {A S : Type*} [Semigroup S]

def tableTyping (f : A → S) : FreeMonoid A →* WithOne S :=
  FreeMonoid.lift (fun a => (f a : WithOne S))

theorem tableTyping_eq_extend (s : PosWord A →ₙ* S) :
    tableTyping (fun a => s (letter a)) = extendTyping s := by
  apply FreeMonoid.hom_eq
  intro a
  rw [show FreeMonoid.of a=(letter a : PosWord A).val from rfl, extendTyping_pos]
  exact FreeMonoid.lift_eval_of _ _

/-- A metered spelling evaluator. This counts multiplication calls,
not table lookups, equality of codes or the size of a multiplication
implementation. -/
def multiplyLetters (f : A → S) : List A → WithOne S × ℕ
  | [] => (1,0)
  | a::w =>
    let p := multiplyLetters f w
    ((f a : WithOne S)*p.1,p.2+1)

theorem multiplyLetters_spec (f : A → S) (w : List A) :
    multiplyLetters f w = (tableTyping f (ofList w),w.length) := by
  induction w with
  | nil => simp [multiplyLetters]
  | cons a w ih =>
    change ((f a : WithOne S)*(multiplyLetters f w).1, (multiplyLetters f w).2+1) =
      (tableTyping f (of a*ofList w),w.length+1)
    rw [ih,map_mul]
    rfl

section ObserverBudget

variable [DecidableEq A]

private theorem recordedFactor_length {D : Finset (List A)} {x : List A} (hx : x ∈ factors D) :
    x.length ≤ evidenceLength D := by
  obtain ⟨l,r,hr⟩ := factors_spec.mp hx
  have h := Finset.single_le_sum
    (f := fun w : List A => w.length+1) (fun _ _ => Nat.zero_le _) hr
  exact (show x.length ≤ (l++x++r).length+1 by simp only [List.length_append]; omega).trans h

/-- Meter for evaluating the two letter types for every candidate
context edge. Even without caching, the number of observer
multiplications is polynomial in the data size. -/
theorem candidateTypeMultiplications (f : A → S) (D : Finset (List A)) :
    (∑ p ∈ (factors D ×ˢ factors D),
        ((multiplyLetters f p.1).2+(multiplyLetters f p.2).2)) ≤ 2*(evidenceLength D)^5 := by
  let n := evidenceLength D
  have hcount : (factors D ×ˢ factors D).card ≤ (n^2)^2 := by
    rw [Finset.card_product,pow_two]
    exact Nat.mul_le_mul (factors_card D) (factors_card D)
  calc
    _ ≤ ∑ _p ∈ (factors D ×ˢ factors D), (2*n) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
      simp only [multiplyLetters_spec]
      exact (Nat.add_le_add (recordedFactor_length h₁) (recordedFactor_length h₂)).trans_eq
        (Nat.two_mul _).symm
    _ = _ := by rw [Finset.sum_const,smul_eq_mul]
    _ ≤ (n^2)^2*(2*n) := Nat.mul_le_mul_right _ hcount
    _ = _ := by rw [show (n^2)^2*(2*n)=2*n^5 by ring]

end ObserverBudget

variable [Fintype A] [DecidableEq A] [DecidableEq S]
local instance letterTableWordEq : DecidableEq (FreeMonoid A) := wordListDecEq
local instance letterTableWithOneEq : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))

/-- The real executable input interface is a finite observer table
of letter values, rather than the proof-level extension. -/
def machineFromLetterTypes (f : A → S) : TextLearner.Machine (FreeMonoid A) :=
  executableMachine (tableTyping f)

theorem machineFromLetterTypes_eq (s : PosWord A →ₙ* S) :
    machineFromLetterTypes (fun a => s (letter a)) = executableMachine (extendTyping s) := by
  rw [machineFromLetterTypes,tableTyping_eq_extend]

end P11.FixedTyping.DirectWordRec

namespace P11.FixedTyping.GeneralCFG

open FreeMonoid
open BinaryCFG (manuscriptSentinelDegree)
open DirectWordRec NullableBinaryCFG

variable {A S : Type*} [Fintype A] [DecidableEq A] [Semigroup S] [Fintype S] [DecidableEq S]

local instance observerDegreeWordEq : DecidableEq (FreeMonoid A) := wordListDecEq
local instance observerDegreeWithOneFinite : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))

/-- Instantiate the theorem for the learner computed just from the
letter-type table and semigroup multiplication. -/
theorem evidence_degree_for_letter_types (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (hF : FibreCondition K s) :
    let M := machineFromLetterTypes (fun a => s (letter a))
    ∃ c : ℕ, ∀ {N : Type*} [Fintype N] [DecidableEq N] (G : GeneralCFG N A)
      (T : ℕ) (_ : G.lang.Nonempty) (_ : PositiveWordSubst G.lang s), G.HasShort T →
      ∃ F σ, Characteristic (extendTyping s) G.lang F ∧
        TxtExOn M.hyp M.lang G.lang ∧ SemanticLock M.hyp M.lang G.lang σ ∧
        (∑ w ∈ F, (w.length+1)) ≤
          c*(G.normalizationBudget T)^(3*manuscriptSentinelDegree (Fintype.card S)+4) ∧
        (σ.map (fun w => w.length+1)).sum ≤
          c*(G.normalizationBudget T)^(3*manuscriptSentinelDegree (Fintype.card S)+4) := by
  simp only [machineFromLetterTypes_eq]
  exact executable_word_evidence_degree K s onto hF

end P11.FixedTyping.GeneralCFG
