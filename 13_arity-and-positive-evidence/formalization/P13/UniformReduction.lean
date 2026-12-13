import P13.CollectBoundedLanguage
import P13.CollectRuntime

/-! Consolidated statement of Paper 13, Theorem 3.5, with separate
semantics, fixed bounded regular range, quotient growth, and the
unit-cost list-cell debit. -/
namespace P13.Collect

open P11.FixedTyping

variable {A S : Type*} [Semigroup S]

theorem uniform_reduction_metered [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) (cutAllowance : ℕ) :
    let c := blockLength A S
    let k := Fintype.card A^c
    ∃ (R : RegularExpression A) (bases : List (Word A)),
      (∀ w : Word A, w.toList ∈ R.matches' → Fits bases w) ∧
      (∀ N, ({w : Word A | w.length≤N ∧ w.toList ∈ R.matches'}).ncard ≤
        Nat.card (Skeleton A c k)*(N+1)^k) ∧
      (∀ N, (classesUpTo s N).ncard ≤ Nat.card (Skeleton A c k)*(N+1)^k) ∧
      ∀ w : Word A,
        (normalizeMetered s cutAllowance w).1.toList ∈ R.matches' ∧
        Preserves s w (normalizeMetered s cutAllowance w).1 ∧
        (normalizeMetered s cutAllowance w).2 ≤
          w.length*(w.length+stepConstant c k cutAllowance)+7*w.length+12*k+2 := by
  let c := blockLength A S
  let k := Fintype.card A^c
  obtain ⟨R,bs,hR,hB⟩ := one_power_fixed_product (A:=A) c k
  refine ⟨R,bs,hB,?_,quotient_one_power_card s,fun w => ⟨?_,?_,normalizeMetered_le s cutAllowance w⟩⟩
  · intro N
    have he : {w : Word A | w.length≤N ∧ w.toList ∈ R.matches'} =
        {w : Word A | w.length≤N ∧ OnePowerShape c k w} := by
      ext w
      simp only [Set.mem_setOf_eq,hR]
    rw [he]
    exact one_power_card c k N
  · rw [normalizeMetered_fst]
    exact (hR _).mpr (normalize_one_power s w)
  · rw [normalizeMetered_fst]
    exact normalize_sound s w

end P13.Collect
