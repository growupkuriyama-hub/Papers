import P13.PrintedCount
import P13.PrintedExamples
import P13.TransientWords
import P13.BracketExample
import P13.LowerExponentialDominates
import Mathlib.Logic.Equiv.List

/-! The sentence after Theorem 2.7, that polynomial evidence suffices exactly if there are two
holes or TC(s) holds, Corollary 7.5 in the printed form, and the two typings onto U₁ of
Section 7.5. -/
namespace P13.Printed

open Finset P11.FixedTyping P13.General P13.Observation P13.MainEvidence
open P13.TupleContext hiding fill

section Boundary
variable {A S : Type} [Fintype A] [DecidableEq A] [Semigroup S] [Fintype S] [DecidableEq S]

omit [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] in
/-- Polynomial evidence suffices for the target class: one operator and one polynomial for all
targets and all their presentations. -/
def Suffices (s : PosWord A →ₙ* S) (f h : ℕ) : Prop :=
  ∃ (op : Operator A) (c d : ℕ), ∀ {N : Type} [Fintype N] (G : Grammar A N)
    (P : Finset (N × Rule A N)) (t : ℕ), Presents s f h G P t → ∃ F : Finset (Word A),
      OperatorTexts.Characteristic op.build op.lang (words (lang G)) F ∧
        cost F ≤ c*(size P + t + 1)^d

/-- Polynomial evidence suffices exactly when h ≥ 2 or TC(s) holds. -/
theorem suffices_iff (I : MinimalIdeal S) (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    {f h : ℕ} (hf : 0 < f) (hfh : f ≤ h) : Suffices s f h ↔ (2 ≤ h ∨ FibreCondition I s) := by
  classical
  constructor
  · rintro ⟨op, c, d, hop⟩
    by_contra bad
    haveI : Countable A := Finite.to_countable
    haveI : Countable (Word A) := inferInstanceAs (Countable (List A))
    letI : Encodable (Word A) := Encodable.ofCountable _
    obtain ⟨b, hb⟩ := evidence_lower I s onto hf hfh bad
    obtain ⟨n, hn, hbig⟩ := P13.Lower.exists_exponential_beats_monomial (c * b^d) d
    obtain ⟨N, _, G, P, t, w, hP, _, _, hsz, _, hlen, _, hmust, _⟩ := hb n hn
    obtain ⟨F, hF, hcost⟩ := hop G P t hP
    have hw : w ∈ F := hmust op.build op.lang (fun L hL => by
      obtain ⟨M, _, G', P', t', hP', rfl⟩ := hL
      obtain ⟨F', hF', _⟩ := hop G' P' t' hP'
      exact ⟨F', hF'⟩) F hF
    have h1 : w.length + 1 ≤ cost F := Finset.single_le_sum
      (f := fun w : Word A => w.length + 1) (fun _ _ => Nat.zero_le _) hw
    have h2 : c*(size P + t + 1)^d ≤ c * b^d * n^d := by
      rw [mul_assoc, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsz _)
    omega
  · intro ok
    obtain ⟨_, c, d, hS⟩ := evidence_upper I s onto hf hfh univ.toList
      (fun a => Finset.mem_toList.mpr (mem_univ a)) ok
    exact ⟨_, c, d, fun G P t hP => hS G P t hP⟩

end Boundary

/-- Corollary 7.5. With one hole polynomial evidence suffices for every onto typing over every
alphabet if and only if the semigroup is a local group. -/
theorem all_letter_assignments {S : Type} [Semigroup S] [Fintype S] [DecidableEq S]
    (I : MinimalIdeal S) :
    (∀ (A : Type) [Fintype A] [DecidableEq A] (s : PosWord A →ₙ* S), Function.Surjective s →
      Suffices s 1 1) ↔ LocalGroup S := by
  classical
  rw [← Transient.all_letters_iff_local_group I]
  constructor
  · intro H A _ s onto
    letI := Fintype.ofFinite A
    exact ((suffices_iff I s onto Nat.one_pos le_rfl).mp (H A s onto)).resolve_left (by omega)
  · intro H A _ _ s onto
    exact (suffices_iff I s onto Nat.one_pos le_rfl).mpr (Or.inr (H A s onto))

/-- Corollary 7.5, two or more holes: polynomial evidence suffices for every finite semigroup. -/
theorem two_holes_suffice {A S : Type} [Fintype A] [DecidableEq A] [Semigroup S] [Fintype S]
    [DecidableEq S] (I : MinimalIdeal S) (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    {f h : ℕ} (hf : 0 < f) (hfh : f ≤ h) (h2 : 2 ≤ h) : Suffices s f h :=
  (suffices_iff I s onto hf hfh).mpr (Or.inl h2)

/-- Section 7.5: two typings onto the same semigroup U₁. With one hole polynomial evidence
suffices for s_B and not for s_U, so the semigroup alone does not decide the question. -/
theorem semigroup_does_not_decide :
    letI : Semigroup Bool := Examples.Brackets.zeroSemigroup
    letI : Fintype Lower.Source := Examples.Brackets.sourceFinite
    ∀ _ : MinimalIdeal Bool, Function.Surjective Examples.Brackets.sB ∧
      Function.Surjective Examples.Brackets.sU ∧ Suffices Examples.Brackets.sB 1 1 ∧
        ¬ Suffices Examples.Brackets.sU 1 1 := by
  letI : Semigroup Bool := Examples.Brackets.zeroSemigroup
  letI : Fintype Lower.Source := Examples.Brackets.sourceFinite
  intro I
  obtain ⟨h1, h2, h3, h4⟩ := Examples.Brackets.two_typings I
  refine ⟨h1, h2, (suffices_iff I _ h1 Nat.one_pos le_rfl).mpr (Or.inr h3), fun h => ?_⟩
  exact ((suffices_iff I _ h2 Nat.one_pos le_rfl).mp h).elim (by omega) h4

end P13.Printed
