import P13.PhysicalTableRead.TwoTrackRegisterValue
import P13.PhysicalInputRead.TwoTrackCounterScan

/-! Mathematical specification of a fixed-width bank operation.
Only one column changes, even if the two operand columns coincide. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

abbrev Row (C : ℕ) := Fin C → Bool

def writeCol {C : ℕ} (dst : Fin C) (b : Bool) (w : Row C) : Row C :=
  fun i => if i=dst then b else w i

def evaluate {C : ℕ} (mode : Register.Mode) (src dst : Fin C) (f : Bool) :
    List (Row C) → Bool × List (Row C)
  | [] => (f,[])
  | w::ws =>
    let p := Register.cell mode f (w src) (w dst)
    let q := evaluate mode src dst p.1 ws
    (q.1,writeCol dst p.2 w::q.2)

def column {C : ℕ} (i : Fin C) (ws : List (Row C)) : List Bool := ws.map (· i)
def pair {C : ℕ} (src dst : Fin C) (ws : List (Row C)) : List Register.Row :=
  ws.map (fun w => (w src,w dst))

@[simp] theorem eval_length {C : ℕ} (mode : Register.Mode) (src dst : Fin C) (f : Bool)
    (ws : List (Row C)) : (evaluate mode src dst f ws).2.length=ws.length := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih => simp [evaluate,ih]

theorem eval_flag {C : ℕ} (mode : Register.Mode) (src dst : Fin C) (f : Bool)
    (ws : List (Row C)) :
    (evaluate mode src dst f ws).1=(Register.run mode f (pair src dst ws)).1 := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih => exact ih _

theorem eval_destination {C : ℕ} (mode : Register.Mode) (src dst : Fin C) (f : Bool)
    (ws : List (Row C)) :
    column dst (evaluate mode src dst f ws).2 =
      Register.right (Register.run mode f (pair src dst ws)).2 := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    change (writeCol dst _ w dst)::column dst (evaluate mode src dst _ ws).2 = _
    rw [ih]
    simp [evaluate,pair,Register.run,Register.right,writeCol]

theorem other_column {C : ℕ} (mode : Register.Mode) (src dst i : Fin C) (f : Bool)
    (ws : List (Row C)) (h : i≠dst) : column i (evaluate mode src dst f ws).2=column i ws := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    change (writeCol dst _ w i)::column i (evaluate mode src dst _ ws).2 = _
    rw [ih]
    simp [writeCol,h,column]

@[simp] theorem right_pair {C : ℕ} (src dst : Fin C) (ws : List (Row C)) :
    Register.right (pair src dst ws)=column dst ws := by simp [Register.right,pair,column,List.map_map]

@[simp] theorem left_pair {C : ℕ} (src dst : Fin C) (ws : List (Row C)) :
    Register.left (pair src dst ws)=column src ws := by simp [Register.left,pair,column,List.map_map]

theorem copy_destination {C : ℕ} (src dst : Fin C) (f : Bool) (ws : List (Row C)) :
    column dst (evaluate .copy src dst f ws).2=column src ws := by
  rw [eval_destination,Register.copy_right,left_pair]

theorem compare_flag {C : ℕ} (src dst : Fin C) (f : Bool) (ws : List (Row C)) :
    (evaluate .compare src dst f ws).1=false ↔ f=false ∧ column src ws=column dst ws := by
  rw [eval_flag,Register.compare_flag,left_pair,right_pair]

theorem add_value {C : ℕ} (src dst : Fin C) (f : Bool) (ws : List (Row C)) :
    Counter.value (column dst (evaluate .add src dst f ws).2) +
      2^ws.length*Register.bit (evaluate .add src dst f ws).1 =
    Counter.value (column dst ws)+Counter.value (column src ws)+Register.bit f := by
  have hp : (pair src dst ws).length=ws.length := List.length_map ..
  simpa only [eval_destination,eval_flag,right_pair,left_pair,hp] using Register.add_value f (pair src dst ws)

theorem subtract_value {C : ℕ} (src dst : Fin C) (f : Bool) (ws : List (Row C)) :
    Counter.value (column dst (evaluate .subtract src dst f ws).2) +
      Counter.value (column src ws)+Register.bit f =
    Counter.value (column dst ws)+2^ws.length*Register.bit (evaluate .subtract src dst f ws).1 := by
  have hp : (pair src dst ws).length=ws.length := List.length_map ..
  simpa only [eval_destination,eval_flag,right_pair,left_pair,hp] using Register.subtract_value f (pair src dst ws)

def RowBits {C : ℕ} (t : ℕ → Symbol) (j : ℕ) (w : Row C) : Prop :=
  ∀ p, t (j+p.val)=Counter.payload (w p)

theorem RowBits.write {C : ℕ} {t : ℕ → Symbol} {j : ℕ} {w : Row C}
    (h : RowBits t j w) (dst : Fin C) (b : Bool) :
    RowBits (put t (j+dst.val) (Counter.payload b)) j (writeCol dst b w) := by
  intro p
  by_cases hp : p=dst
  · simp [put,writeCol,hp]
  · have hq : j+p.val≠j+dst.val := by
      intro he
      exact hp (Fin.ext (by omega))
    simp only [put,writeCol,if_neg hp,if_neg hq,h p]

end P11.Complexity.WorkTape.TwoTrack.Wide
