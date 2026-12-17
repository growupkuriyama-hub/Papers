import P11.TwoTrackArcAdvance

/-! The two remaining local guards for a countdown walk. A borrow
(or equality) controls the next program location. These are arithmetic
facts about the concrete bank operations, not a proof of a walk loop. -/
namespace P11.Complexity.WorkTape.TwoTrack.Outgoing

open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open Counter (value)
open Wide (Row column)

def fuel : Fin C := 7
def target : Fin C := 0
def decrement : Wide.Command C := ⟨.subtract,zero,fuel,true⟩
def compareTarget : Wide.Command C := ⟨.compare,rowSlot,target,false⟩

theorem decrement_zero_iff (ws : List (Row C)) (hz : value (column zero ws)=0) :
    (decrement.effect ws).1=true ↔ value (column fuel ws)=0 := by
  rw [show decrement.effect ws=Wide.evaluate .subtract zero fuel true ws from rfl,
    Wide.bank_borrow_iff zero fuel ws hz]

theorem decrement_value (ws : List (Row C)) (hz : value (column zero ws)=0)
    (hh : (decrement.effect ws).1=false) :
    value (column fuel (decrement.effect ws).2)+1=value (column fuel ws) := by
  have h := Wide.subtract_value zero fuel true ws
  change (Wide.evaluate .subtract zero fuel true ws).1=false at hh
  rw [hz,hh] at h
  simp [Register.bit] at h
  exact h

theorem decrement_frame (ws : List (Row C)) (p : Fin C) (hp : p≠fuel) :
    column p (decrement.effect ws).2=column p ws :=
  Wide.other_column .subtract zero fuel p true ws hp

private theorem fixed_width_value_eq (xs ys : List Bool) (hl : xs.length=ys.length) :
    value xs=value ys ↔ xs=ys := by
  constructor
  · intro hv
    induction xs generalizing ys with
    | nil => simpa using hl.symm
    | cons x xs ih =>
      cases ys with
      | nil => simp at hl
      | cons y ys =>
        have hh : xs.length=ys.length := by simpa using hl
        cases x <;> cases y <;> simp only [value,if_false,if_true,Bool.false_eq_true,Nat.zero_add] at hv
        · rw [ih ys hh (by omega)]
        · omega
        · omega
        · rw [ih ys hh (by omega)]
  · rintro rfl; rfl

theorem compare_target_iff (ws : List (Row C)) :
    (compareTarget.effect ws).1=false ↔ value (column rowSlot ws)=value (column target ws) := by
  change (Wide.evaluate .compare rowSlot target false ws).1=false ↔ _
  rw [Wide.compare_flag, fixed_width_value_eq _ _ (by simp [column])]
  simp

/-- Exactly k transitions suffice wherever the indexed graph has
an at-most-k walk, because the vertex itself is always a legal
next indexed choice. The actual physical encoding for this argument
must contain the diagonal, as in indexed_advance_iff. -/
inductive ExactWalk {N : ℕ} (A : Fin N → Fin N → Bool) (z : Fin N) : ℕ → Fin N → Prop
  | done : ExactWalk A z 0 z
  | step {k p q} : HasArc (Wide.graphDelta A) p q → ExactWalk A z k q → ExactWalk A z (k+1) p

theorem exact_stays {N : ℕ} (A : Fin N → Fin N → Bool) (z : Fin N) (k : ℕ) :
    ExactWalk A z k z := by
  induction k with
  | zero => exact .done
  | succ k ih =>
    exact .step ((Wide.graphArc_iff A z z).mp (by simp [Wide.graphArc])) ih

theorem exact_walk_iff {N : ℕ} (A : Fin N → Fin N → Bool) (z p : Fin N) (k : ℕ) :
    ExactWalk A z k p ↔ Walk (Wide.graphDelta A) z k p := by
  constructor
  · intro h
    induction h with
    | done => exact .stop 0
    | step he _ ih =>
      obtain ⟨x,he⟩ := he
      rw [←he] at ih
      exact .move x ih
  · intro h
    induction h with
    | stop k => exact exact_stays A z k
    | move a _ ih => exact .step ⟨a,rfl⟩ ih


open CommandLoop

abbrev walkControlSize := Wide.size C+advanceSize

def advanceBlock : Block 2 2 where
  controls := advanceSize
  source := advance
  returned p := if advanceExit p then some 0 else none

def walkBlock (p : Fin 3) : Block 2 2 :=
  if p=0 then arithmeticBlock decrement else if p=1 then advanceBlock else arithmeticBlock compareTarget

theorem fits_walkBlock (p : Fin 3) : (walkBlock p).controls≤walkControlSize := by
  unfold walkBlock
  split
  · decide
  · split <;> decide

def walkBranch (p : Fin 3) (f : Fin 2) (_ : P11.Complexity.WorkTape.InputSymbol)
    (_ : Symbol) (_ : Fin 2) : Jump 3 :=
  if p=0 then .next (if f=1 then 2 else 1) .stay .right
  else if p=1 then .next 0 .stay .right
  else if f=0 then .accept else .reject

/-- Candidate implementation of the variable-length walk. The
command-local guard and advance proofs precede this definition.
The whole-driver acceptance theorem is a separate obligation. -/
def walkDriver : Driver 3 walkControlSize 2 2 := blocks walkBlock fits_walkBlock 0 walkBranch

def walkStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config walkControlSize n :=
  some (some ((walkDriver.cmd 0).initial,i,b+1,t))

end P11.Complexity.WorkTape.TwoTrack.Outgoing
