import P13.TupleLearningSignature
import P13.ReducedContextNames
import P13.CollectSharpRegular

/-! Whole-word reduction for observed tuples at the root. Bounds for
the image count apply even when the preimage witness table is huge. -/
namespace P13.MCFG.TupleLearning
open P11.FixedTyping P13.Completion P13.TupleContext P13.Collect

variable {A S : Type*} [Semigroup S] [Fintype A] [DecidableEq A]
variable [Fintype S] [DecidableEq S] (s : PosWord A →ₙ* S)

theorem reduction_dataOK {f : ℕ} (hf : 0<f) {L : Set (Word A)} (hL : SubTwo L s) :
    (signature hf s).DataOK (ReducedNames.tuple s (d:=1)) (liftLang L) := by
  intro w
  change normalize s (w 0).val∈L ↔ (w 0).val∈L
  have he := ((normalize_sound s (w 0).val).dist L hL) 1 1
  simpa only [one_mul,mul_one] using he.symm

theorem witness_image_bound :
    let c := blockLength A S
    let k := Fintype.card A^c
    ∃ R : RegularExpression A,
      (∀ w : Word A, (normalize s w).toList∈R.matches') ∧
      ∀ n (K : Finset (Word A)), (∀ w∈K, w.length≤n ∧ w.toList∈R.matches') →
        K.card≤Nat.card (Skeleton A c k)*(n+1)^k ∧
        (∑ w∈K,(1+w.length))≤Nat.card (Skeleton A c k)*(n+1)^(k+1) := by
  obtain ⟨R,hR,hN⟩ := normalize_sharp_growth s
  refine ⟨R,fun w => (hN w).1,?_⟩
  intro n K hK
  let X := {w : Word A | w.length≤n ∧ w.toList∈R.matches'}
  have he : X.Finite := (Set.toFinite (Set.univ : Set (ShortWord A n)) |>.image Subtype.val).subset
    (fun w hw => ⟨⟨w,hw.1⟩,Set.mem_univ _,rfl⟩)
  have hc := Set.ncard_le_ncard (show (K : Set (Word A))⊆X from hK) he
  rw [Set.ncard_coe_Finset] at hc
  have hBound := hc.trans (hR n)
  refine ⟨hBound,?_⟩
  calc
    _ ≤ ∑ _ ∈ K,(1+n) := Finset.sum_le_sum (fun w hw => Nat.add_le_add_left (hK w hw).1 _)
    _ = K.card*(n+1) := by simp [Nat.add_comm]
    _ ≤ Nat.card (Skeleton A (blockLength A S) (Fintype.card A^blockLength A S))*
        (n+1)^(Fintype.card A^blockLength A S+1) := by
      rw [pow_succ,←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hBound

end P13.MCFG.TupleLearning
