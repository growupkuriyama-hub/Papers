import P13.MeteredReducedOperator
import P13.MeteredShapeFixed

/-! Discharge the reduced recognizer parameter using the collector's
precise regular codomain. Alphabet, block cover, and skeleton
compiler are finite, executable control data for the fixed typing. -/
namespace P13.MCFG.TupleLearning.NativeLearner.Metered

open P11.FixedTyping P11.WordWork P13.Collect
open P13.MCFG.TupleLearning.Candidates
open P13.Collect.BoundedWordEnumeration.Metered P13.Collect.ShapeRecognizer

variable {A S : Type*} [DecidableEq A] [Fintype A] [Semigroup S] [DecidableEq S] [Fintype S] {f : ℕ}
local instance fixedOperatorWordEq : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def fixedReducedRun (s : PosWord A→ₙ* S) (allowance : ℕ) (alphabet : List A)
    (K : List (Word A)) (hf : 0<f) (R : ℕ) (w : Word A) : Work Bool :=
  let c := blockLength A S
  let k := Fintype.card A^c
  reducedRun s allowance alphabet (shapeBlocks alphabet c k) K
    (fixedRecognize alphabet c k) hf R w

def fixedReducedRuntime (s : PosWord A→ₙ* S) (allowance f R : ℕ) (alphabet : List A) (D n : ℕ) :=
  let c := blockLength A S
  let k := Fintype.card A^c
  let blocks := shapeBlocks alphabet c k
  let gs := skeletons alphabet c k
  let Q := gs.steps+shapeBudget c k gs.value.length D+1
  reducedRuntime s allowance f R alphabet.length blocks.length (blockMass blocks) D Q n

theorem fixedReducedRun_steps (s : PosWord A→ₙ* S) (allowance : ℕ)
    (alphabet : List A) (ha : ∀ a,a∈alphabet) (K : List (Word A)) (hf : 0<f) (R : ℕ)
    (w : Word A) :
    (fixedReducedRun s allowance alphabet K hf R w).steps≤
      fixedReducedRuntime s allowance f R alphabet (mass K) w.length := by
  unfold fixedReducedRun fixedReducedRuntime
  exact reducedRun_steps s allowance alphabet ha _ K _ _
    (fun v hv => fixedRecognize_steps alphabet _ _ v _ hv) hf R w

theorem fixedReducedRun_exact (s : PosWord A→ₙ* S) (allowance : ℕ)
    (alphabet : List A) (ha : ∀ a,a∈alphabet) (hf : 0<f) (R : ℕ) :
    let c := blockLength A S
    let k := Fintype.card A^c
    ∃ Reg : RegularExpression A,
      (∀ w : Word A,w.toList∈Reg.matches' ↔ OnePowerShape c k w) ∧
      (∀ w : Word A,(normalize s w).toList∈Reg.matches') ∧
      (∀ K w, (fixedReducedRun s allowance alphabet K hf R w).value=
        reducedAccepts (inventory (shapeBlocks alphabet c k) Reg (maximumLength K.toFinset))
          hf s K.toFinset R w) := by
  let c := blockLength A S
  let k := Fintype.card A^c
  obtain ⟨Reg,hr⟩ := one_power_regular (A:=A) c k
  refine ⟨Reg,hr,fun w => (hr (normalize s w)).mpr (normalize_one_power s w),?_⟩
  intro K w
  exact reducedRun_correct s allowance alphabet ha (shapeBlocks alphabet c k) K
    (fixedRecognize alphabet c k) Reg
    (fun v => (fixedRecognize_exact alphabet ha c k v).trans (hr v).symm) hf R w

end P13.MCFG.TupleLearning.NativeLearner.Metered
