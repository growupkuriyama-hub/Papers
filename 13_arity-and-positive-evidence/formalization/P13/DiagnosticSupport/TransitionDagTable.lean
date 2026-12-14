import P13.DiagnosticSupport.TransitionDagReduction
import Mathlib.Tactic.Ring

/-! Ordinal row/column encoding of the DAG hardness reduction. The
output cell is computed directly from its two indices and at most one
input edge record, without computing any reachability information. -/
namespace P11.FixedTyping.LabelledGraph.DagReduction.Table

variable {n m : ℕ}

def Graph (edges : Fin m → Fin n × Fin n) (x y : Fin n) : Prop :=
  ∃ j, edges j = (x,y)

def embed (x : Fin n) : Fin (n+2) := ⟨x.val,by have := x.isLt; omega⟩
def trapId (n : ℕ) : Fin (n+2) := ⟨n,by omega⟩
def doneId (n : ℕ) : Fin (n+2) := ⟨n+1,by omega⟩

def stateId : State (Fin n) → Fin (n+2)
  | .vertex x => embed x
  | .trap => trapId n
  | .done => doneId n

def readState (i : Fin (n+2)) : State (Fin n) :=
  if h : i.val<n then .vertex ⟨i.val,h⟩
  else if i.val=n then .trap else .done

theorem readState_stateId (s : State (Fin n)) : readState (stateId s) = s := by
  cases s with
  | vertex x => simp [readState,stateId,embed,x.isLt]
  | trap => simp [readState,stateId,trapId]
  | done => simp [readState,stateId,doneId]

theorem stateId_readState (i : Fin (n+2)) : stateId (readState i) = i := by
  unfold readState
  split
  · rfl
  · split
    · apply Fin.ext
      simpa [stateId,trapId] using ‹i.val=n›.symm
    · apply Fin.ext
      change n+1=i.val
      have := i.isLt
      omega

def stateEquiv : Fin (n+2) ≃ State (Fin n) :=
  ⟨readState,stateId,stateId_readState,readState_stateId⟩

def arcId (j : Fin m) : Fin (m+3) := ⟨j.val,by have := j.isLt; omega⟩
def finishId (m : ℕ) : Fin (m+3) := ⟨m,by omega⟩
def resetId (m : ℕ) (tag : Bool) : Fin (m+3) :=
  ⟨if tag then m+2 else m+1,by cases tag <;> simp⟩

def readLabel (edges : Fin m → Fin n × Fin n) (j : Fin (m+3)) : Label (Graph edges) :=
  if h : j.val<m then
    let k : Fin m := ⟨j.val,h⟩
    .arc ⟨edges k,⟨k,rfl⟩⟩
  else if j.val=m then .finish else .reset (decide (j.val=m+2))

theorem readLabel_arcId (edges : Fin m → Fin n × Fin n) (j : Fin m) :
    readLabel edges (arcId j) = Label.arc ⟨edges j,⟨j,rfl⟩⟩ := by
  simp [readLabel,arcId,j.isLt]

theorem readLabel_finishId (edges : Fin m → Fin n × Fin n) :
    readLabel edges (finishId m) = Label.finish := by simp [readLabel,finishId]

theorem readLabel_resetId (edges : Fin m → Fin n × Fin n) (b : Bool) :
    readLabel edges (resetId m b) = Label.reset b := by
  cases b <;> simp [readLabel,resetId]

theorem readLabel_surjective (edges : Fin m → Fin n × Fin n) :
    Function.Surjective (readLabel edges) := by
  intro a
  cases a with
  | finish => exact ⟨finishId m,readLabel_finishId edges⟩
  | reset b => exact ⟨resetId m b,readLabel_resetId edges b⟩
  | arc e =>
    obtain ⟨⟨x,y⟩,⟨j,hj⟩⟩ := e
    refine ⟨arcId j,(readLabel_arcId edges j).trans ?_⟩
    exact congrArg Label.arc (Subtype.ext hj)

theorem readLabel_injective (edges : Fin m → Fin n × Fin n)
    (hi : Function.Injective edges) : Function.Injective (readLabel edges) := by
  intro i j h
  by_cases ai : i.val<m
  · by_cases aj : j.val<m
    · simp only [readLabel,dif_pos ai,dif_pos aj,Label.arc.injEq,Subtype.ext_iff] at h
      exact Fin.ext (congrArg (@Fin.val m) (hi h))
    · rw [readLabel,dif_pos ai,readLabel,dif_neg aj] at h
      split at h <;> contradiction
  · by_cases aj : j.val<m
    · rw [readLabel,dif_neg ai,readLabel,dif_pos aj] at h
      split at h <;> contradiction
    · simp only [readLabel,dif_neg ai,dif_neg aj] at h
      by_cases fi : i.val=m <;> by_cases fj : j.val=m
      · exact Fin.ext (fi.trans fj.symm)
      · simp [fi,fj] at h
      · simp [fi,fj] at h
      · simp only [fi,fj,if_false,Label.reset.injEq,decide_eq_decide] at h
        apply Fin.ext
        have il := i.isLt
        have jl := j.isLt
        by_cases he : i.val=m+2
        · have he' := h.mp he; omega
        · have he' : j.val≠m+2 := fun h' => he (h.mpr h'); omega

noncomputable def labelEquiv (edges : Fin m → Fin n × Fin n)
    (h : Function.Injective edges) : Fin (m+3) ≃ Label (Graph edges) :=
  Equiv.ofBijective (readLabel edges) ⟨readLabel_injective edges h,readLabel_surjective edges⟩

/-- Indexed output cell. Trap and done are the two additional rows;
the final three columns are finish and the two literal resets. -/
def cell (edges : Fin m → Fin n × Fin n) (s t : Fin n)
    (i : Fin (n+2)) (j : Fin (m+3)) : Fin (n+2) :=
  if i.val=n+1 then doneId n
  else if hj : j.val<m then
    let e := edges ⟨j.val,hj⟩
    if i.val=e.1.val then embed e.2 else trapId n
  else if j.val=m then
    if i.val=t.val then doneId n else trapId n
  else embed s

private theorem trap_arc (edges : Fin m → Fin n × Fin n) (s t : Fin n)
    (a : {p : Fin n × Fin n // Graph edges p.1 p.2}) :
    delta (E:=Graph edges) s t State.trap (.arc a) = State.trap := by
  rcases a with ⟨⟨x,y⟩,ha⟩
  rfl

theorem cell_refines (edges : Fin m → Fin n × Fin n) (s t : Fin n)
    (i : Fin (n+2)) (j : Fin (m+3)) :
    readState (cell edges s t i j) =
      delta (E:=Graph edges) s t (readState i) (readLabel edges j) := by
  have hl := i.isLt
  by_cases hd : i.val=n+1
  · have ho : ¬ i.val<n := by omega
    have ht : i.val≠n := by omega
    cases h : readLabel edges j <;> simp [cell,hd,readState,doneId,ho,ht,delta,h]
  · by_cases ho : i.val<n
    · let x : Fin n := ⟨i.val,ho⟩
      have hx : readState i = .vertex x := by simp [readState,ho,x]
      rw [hx]
      by_cases hj : j.val<m
      · generalize he : edges (⟨j.val,hj⟩ : Fin m) = e
        obtain ⟨a,b⟩ := e
        have hv : (readLabel edges j) = .arc ⟨(a,b),⟨⟨j.val,hj⟩,he⟩⟩ := by
          unfold readLabel
          rw [dif_pos hj]
          exact congrArg Label.arc (Subtype.ext he)
        rw [hv]
        simp only [cell,hd,if_false,dif_pos hj,he,delta]
        by_cases hh : i.val=a.val
        · have heq : x=a := Fin.ext hh
          simp only [hh,heq,if_true,show readState (embed b)=.vertex b from readState_stateId (.vertex b)]
        · have heq : x≠a := fun h => hh (congrArg Fin.val h)
          simp only [hh,heq,if_false,show readState (trapId n)=State.trap from readState_stateId (State.trap : State (Fin n))]
      · by_cases hf : j.val=m
        · simp only [cell,hd,if_false,dif_neg hj,hf,dif_neg (Nat.lt_irrefl m),if_true,readLabel,delta]
          by_cases hh : i.val=t.val
          · have heq : x=t := Fin.ext hh
            simp only [hh,heq,if_true,show readState (doneId n)=State.done from readState_stateId (State.done : State (Fin n))]
          · have heq : x≠t := fun h => hh (congrArg Fin.val h)
            simp only [hh,heq,if_false,show readState (trapId n)=State.trap from readState_stateId (State.trap : State (Fin n))]
        · simp only [cell,hd,if_false,dif_neg hj,hf,readLabel,delta]
          exact readState_stateId (.vertex s)
    · have ht : i.val=n := by omega
      have hx : readState i = State.trap := by simp [readState,ho,ht]
      rw [hx]
      by_cases hj : j.val<m
      · simp only [cell,hd,if_false,dif_pos hj,readLabel]
        have hne : i.val ≠ (edges ⟨j.val,hj⟩).1.val := by
          have := (edges ⟨j.val,hj⟩).1.isLt
          omega
        have hh := trap_arc edges s t ⟨edges ⟨j.val,hj⟩,⟨⟨j.val,hj⟩,rfl⟩⟩
        simp only [hne,if_false,hh]
        exact readState_stateId State.trap
      · by_cases hf : j.val=m
        · have hne : i.val≠t.val := by have := t.isLt; omega
          simp only [cell,hd,if_false,dif_neg hj,hf,dif_neg (Nat.lt_irrefl m),if_true,hne,readLabel,delta]
          exact readState_stateId State.trap
        · simp only [cell,hd,if_false,dif_neg hj,hf,readLabel,delta]
          exact readState_stateId (.vertex s)

end P11.FixedTyping.LabelledGraph.DagReduction.Table
