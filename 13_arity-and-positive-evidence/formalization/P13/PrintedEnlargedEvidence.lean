import P13.NativeOrdinaryReverse
import P13.NativeUnrestrictedOperator

/-! The explicit tuple-operator definition and the exact data
enlargement combine to give the operator in Proposition 7.7. -/
namespace P13.NativeUnrestrictedOperator

open P11.FixedTyping P13.MCFG P13.TupleContext P13.Completion
open P13.MCFG.TupleLearning.NativeLearner

variable {A S : Type} [DecidableEq A] [Fintype A] [Semigroup S] [DecidableEq S] [Fintype S]
variable {f h : Nat}

local instance printedEnlargedWordEq : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

/-- Result of the printed uncapped tuple operator on the enlarged
data; this describes the output language, not an efficient parser. -/
def printedEnlarged (hf : 0 < f) (s : PosWord A →ₙ* S)
    (alphabet : List A) (K : Finset (Word A)) : Set (Word A) :=
  let K' := NativeUnrestrictedData.data s alphabet K
  {w | (∃ R : Nat, PrintedPositive hf s K' R w) ∨ (w = 1 ∧ (1 : Word A) ∈ K')}

theorem uncapped_language_printed (hf : 0 < f) (s : PosWord A →ₙ* S)
    (alphabet : List A) (K : Finset (Word A)) :
    codeLanguage (uncappedCode hf s alphabet K) = printedEnlarged hf s alphabet K := by
  ext w
  exact (uncappedAccepts_exact hf s alphabet K w).symm.trans
    (ordinary_printed_uncapped_iff hf s (NativeUnrestrictedData.data s alphabet K) w)

theorem printed_enlarged_valid (hf : 0 < f) (s : PosWord A →ₙ* S)
    (alphabet : List A) (all : ∀ a, a ∈ alphabet) (hfh : f ≤ h) (hTwo : 2 ≤ h) :
    OperatorTexts.Valid (printedEnlarged hf s alphabet) id {L | SubUpTo s L h} := by
  intro K L hl hK
  simpa only [id_eq, ← uncapped_language_printed] using
    (uncappedCode_valid hf s alphabet all hfh hTwo K L hl hK)

theorem printed_enlarged_characteristic (hf : 0 < f) (s : PosWord A →ₙ* S)
    (alphabet : List A) {L : Set (Word A)} {F : Finset (Word A)}
    (hc : OperatorTexts.Characteristic (uncappedCode hf s alphabet) codeLanguage L F) :
    OperatorTexts.Characteristic (printedEnlarged hf s alphabet) id L F := by
  refine ⟨hc.1, fun K hs hK => ?_⟩
  change printedEnlarged hf s alphabet K = L
  rw [← uncapped_language_printed]
  exact hc.2 K hs hK

open P13.Lower

/-- The actual printed operator after unrestricted enlargement has a
uniform polynomial-cost characteristic sample. This does not assert a
polynomial algorithm for enumerating unrestricted enlargement. -/
theorem printed_uncapped_samples (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (hf : 0 < f) (hfh : f ≤ h) (hTwo : 2 ≤ h)
    (alphabet : List A) (all : ∀ a, a ∈ alphabet) :
    ∃ C D growth k : Nat, ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (τ : Nat) (e : Bool),
      Admitted s G τ f h → ∃ F : Finset (Word A),
        let n := 2 * τ + max 1 G.g * (C * (G.g + τ + 1)^D)
        OperatorTexts.Characteristic (printedEnlarged hf s alphabet) id (withEmpty G.lang e) F ∧
          (∑ w ∈ F, (w.length + 1)) ≤ growth * (n + 1)^(k + 1) := by
  obtain ⟨_, C, D, growth, k, hs⟩ := uncapped_reduced_samples s onto hf hfh hTwo alphabet all
  refine ⟨C, D, growth, k, ?_⟩
  intro N _ G τ e ha
  obtain ⟨F, hF, _, _, hcost⟩ := hs G τ e ha
  exact ⟨F, printed_enlarged_characteristic hf s alphabet hF, hcost⟩

end P13.NativeUnrestrictedOperator
