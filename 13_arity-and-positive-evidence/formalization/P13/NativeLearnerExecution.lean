import P13.NativeTestSoundness
import P13.TupleLearningReduction

/-! Executable native hypotheses for both local rule-search modes.
The grammar and its query parser use the same finite table. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.Lower P13.Collect
open P13.MCFG.TupleLearning.Candidates

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f : ℕ}

local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff
local instance : DecidableEq (PosWord A) :=
  inferInstanceAs (DecidableEq {w : Word A // w≠1})

def labelFintype (B : Finset (Word A)) : Fintype (Label B f) :=
  inferInstanceAs (Fintype (Unit ⊕ (Sigma (fun i : Fin f =>
    {x : Objects A f i // x∈tuples B (i.val+1)}))))

def ordinarySource (K : Finset (Word A)) : RowSource A f :=
  fun r src dst => BlockTemplateSearch.rowTable (arity:=fun j => (src j).val+1)
    (d:=dst.val+1) (pool K) (1+2*(f*r+f))

def ordinary (hf : 0<f) (s : PosWord A →ₙ* S) (K : Finset (Word A)) (R : ℕ) :
    CountedMCFG A (Label (pool K) f) :=
  compiled (pool K) s id K hf (ordinarySource K) R

def ordinaryAccepts (hf : 0<f) (s : PosWord A →ₙ* S) (K : Finset (Word A)) (R : ℕ) (w : Word A) : Bool :=
  letI : Fintype (Label (pool K) f) := labelFintype _
  letI : DecidableEq (Label (pool K) f) := labelDecidableEq _
  QueryChart.acceptsWithEmpty (ordinary hf s K R) w (decide ((1 : Word A)∈K))

theorem ordinaryAccepts_correct (hf : 0<f) (s : PosWord A →ₙ* S) (K : Finset (Word A))
    (R : ℕ) (w : Word A) :
    ordinaryAccepts hf s K R w=true ↔ w∈(ordinary hf s K R).lang ∨ (w=1 ∧ (1 : Word A)∈K) := by
  letI : Fintype (Label (pool K) f) := labelFintype _
  letI : DecidableEq (Label (pool K) f) := labelDecidableEq _
  exact (QueryChart.correctWithEmpty (ordinary hf s K R) w _).trans
    (or_congr Iff.rfl (and_congr Iff.rfl decide_eq_true_iff))

def reducedSource [Fintype A] : RowSource A f :=
  fun r src dst =>
    (TemplateEnumeration.goodRowTable (arity:=fun j => (src j).val+1) (d:=dst.val+1)
      (max 1 (f*r))).filter (fun rows =>
        let ps := (List.ofFn rows).flatten
        ps.all (fun z => match z with | .inl _ => false | .inr _ => true) ||
          (decide (r=0) && decide (ps.length=1)))

def reduced [Fintype A] [Fintype S] (B : Finset (Word A))
    (hf : 0<f) (s : PosWord A →ₙ* S) (K : Finset (Word A)) (R : ℕ) :
    CountedMCFG A (Label B f) :=
  compiled B s (normalize s) K hf (reducedSource (A:=A)) R

def reducedAccepts [Fintype A] [Fintype S] (B : Finset (Word A))
    (hf : 0<f) (s : PosWord A →ₙ* S) (K : Finset (Word A)) (R : ℕ) (w : Word A) : Bool :=
  letI : Fintype (Label B f) := labelFintype _
  letI : DecidableEq (Label B f) := labelDecidableEq _
  QueryChart.acceptsWithEmpty (reduced B hf s K R) w (decide ((1 : Word A)∈K))

theorem reducedAccepts_correct [Fintype A] [Fintype S] (B : Finset (Word A))
    (hf : 0<f) (s : PosWord A →ₙ* S) (K : Finset (Word A)) (R : ℕ) (w : Word A) :
    reducedAccepts B hf s K R w=true ↔ w∈(reduced B hf s K R).lang ∨ (w=1 ∧ (1 : Word A)∈K) := by
  letI : Fintype (Label B f) := labelFintype _
  letI : DecidableEq (Label B f) := labelDecidableEq _
  exact (QueryChart.correctWithEmpty (reduced B hf s K R) w _).trans
    (or_congr Iff.rfl (and_congr Iff.rfl decide_eq_true_iff))

end P13.MCFG.TupleLearning.NativeLearner
