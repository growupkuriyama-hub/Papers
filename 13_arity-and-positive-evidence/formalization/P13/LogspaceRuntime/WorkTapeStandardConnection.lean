import P13.LogspaceRuntime.WorkTapeCounting
import P13.LogspaceRuntime.WorkTapeTruncation
import Mathlib.Tactic.Ring

/-! Close the machine-language semantic connection on any given
workspace bound. The ordinary machine need not stop on every branch. -/
namespace P11.Complexity.WorkTape

open Relation P11.FixedTyping.LabelledGraph

/-- The same fixed program is run on inputs of every length. This is
a bound on successful computations, weaker than bounding every
computation branch, but sufficient to obtain the quantitative
simulator and reductions. -/
def AcceptingSpace {q c : ℕ} (M : Program q c) (cap : ℕ → ℕ) : Prop :=
  ∀ {n} (input : Fin n → Bool) (w : List (Fin c)),
    read (unboundedStep M input) (unboundedStart M) w = none →
      Within M input (cap n) (unboundedStart M) w

theorem standard_acceptance_iff_failure {q c n : ℕ} (M : Program q c) (cap : ℕ → ℕ)
    (space : AcceptingSpace M cap) (input : Fin n → Bool) :
    Reach (unboundedStep M input) (unboundedStart M) none ↔
      ¬ TableCondition (reductionTable (k:=cap n) M input) :=
  (accepts_iff_unbounded_of_bound M input (cap n) (space input)).symm.trans
    (accepts_iff_failure M input)

/-- With a logarithmic bound on the accepting branches, the ordinal
emitter uses an affine number of bits in the input-length envelope,
with constants depending only on the fixed program and space bound. -/
theorem standard_reduction_bits {q c n : ℕ} (M : Program q c) (cap : ℕ → ℕ)
    (input : Fin n → Bool) (ell scale slack h : ℕ)
    (hq : q≤2^h) (hc : c≤2^h) (hn : n+2≤2^ell) (hk : cap n+1≤scale*ell+slack) :
    let k := cap n
    let b := h+ell+2*(scale*ell+slack)+2
    Fintype.card (DagReduction.Table.MatrixEmitterRegisters (width q n k)
      (DagReduction.Table.edgeList (dagEdge (k:=k) M input)).length ×
      MachineEmitterRegisters q c n k) ≤ 2^(70*b+95) := by
  dsimp only
  exact composed_emitter_bits M input _
    (size_bit_bound q n (cap n) ell scale slack h hq hn hk)
    (hc.trans (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The nonacceptance characterization applies to unrestricted
machines once the accepting-space bound is supplied. Counting uses
the packed finite configuration graph, not an unbounded tape graph. -/
theorem standard_nonacceptance_iff_counting {q c n : ℕ} (M : Program q c) (cap : ℕ → ℕ)
    (space : AcceptingSpace M cap) (input : Fin n → Bool) :
    let k := cap n
    let w := size q n k
    let d := packedOrdinalStep (k:=k) M input
    let states := List.finRange w
    (¬ Reach (unboundedStep M input) (unboundedStart M) none) ↔
      ∃ z, Stream.Counts d (first q c n k M) (packedArcBit M input) states (w-1) z ∧
        Stream.Survey d (first q c n k M) (w-1) (fun i => decide (i=last q n k))
          states z false := by
  dsimp only
  exact (not_congr (accepts_iff_unbounded_of_bound M input (cap n) (space input)).symm).trans
    (not_accepts_iff_counting M input)

/-- A computable input-length envelope, including the empty word. -/
def inputBits (n : ℕ) : ℕ := (n+1).log2+1

theorem inputBits_covers (n : ℕ) : n+2≤2^(inputBits n) := by
  apply Nat.succ_le_of_lt
  exact (Nat.log2_lt (by omega : n+1≠0)).mp (Nat.lt_succ_self _)

def logarithmicCut (scale slack n : ℕ) := scale*inputBits n+slack

/-- A fixed bounded-control program, with a uniformly logarithmic
accepting-space bound, reduces to failure of (F) with uniform
constants in the scratch-space analysis. -/
theorem uniform_machine_reduction {q c : ℕ} (M : Program q c) (scale slack : ℕ)
    (space : AcceptingSpace M (logarithmicCut scale slack)) :
    ∃ C D : ℕ, ∀ {n} (input : Fin n → Bool),
      let k := logarithmicCut scale slack n
      (Reach (unboundedStep M input) (unboundedStart M) none ↔
        ¬ TableCondition (reductionTable (k:=k) M input)) ∧
      Fintype.card (DagReduction.Table.MatrixEmitterRegisters (width q n k)
        (DagReduction.Table.edgeList (dagEdge (k:=k) M input)).length ×
        MachineEmitterRegisters q c n k) ≤ 2^(C*inputBits n+D) := by
  let h := q+c+1
  have hq : q≤2^h := (show q≤h by dsimp [h]; omega).trans (show h < 2^h from Nat.lt_two_pow_self).le
  have hc : c≤2^h := (show c≤h by dsimp [h]; omega).trans (show h < 2^h from Nat.lt_two_pow_self).le
  refine ⟨70*(2*scale+1),70*(h+2*(slack+1)+2)+95,?_⟩
  intro n input
  refine ⟨standard_acceptance_iff_failure M _ space input,?_⟩
  have hb := standard_reduction_bits M (logarithmicCut scale slack) input (inputBits n)
    scale (slack+1) h hq hc (inputBits_covers n) (by unfold logarithmicCut; omega)
  dsimp only at hb
  have equal (b : ℕ) :
      70*(h+b+2*(scale*b+(slack+1))+2)+95 =
        (70*(2*scale+1))*b+(70*(h+2*(slack+1)+2)+95) := by ring
  exact hb.trans_eq (congrArg (fun e : ℕ => (2:ℕ)^e) (equal _))

end P11.Complexity.WorkTape
