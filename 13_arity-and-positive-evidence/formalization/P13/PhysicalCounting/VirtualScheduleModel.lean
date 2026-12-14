import P13.PhysicalCounting.VirtualDownPacket
import P13.PhysicalCounting.VirtualDriverRefinement

/-! The three dispatch phases are a refinement of the original
downstream program, with exactly its choices and exact output word.
This abstract layer is connected separately to the tape reports. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.WriteOnlyOutput TwoTrack.CommandLoop

abbrev Live (q n k : ℕ) := Fin q × Fin (n+2) × Fin (k+1) × Fin (2^(k+1))

inductive Schedule (c q n k : ℕ) where
  | choose (s : Live q n k)
  | packet (a : Fin c) (s : Live q n k)
  | status (p : Packed q n k)

def scheduleNext {q c n k : ℕ} (B : BinaryWriter q c) (y : Fin n→Bool)
    (m : Schedule c q n k) (a : Fin c) : Option (Option (Schedule c q n k)) :=
  match m with
  | .choose s => some (some (.packet a s))
  | .packet z s => some (some (.status (packedStep B.machine y (some (some s)) z)))
  | .status none => none
  | .status (some none) => some none
  | .status (some (some s)) => some (some (.choose s))

def scheduleEmit {q c n k : ℕ} (B : BinaryWriter q c) (y : Fin n→Bool)
    (m : Schedule c q n k) (_ : Fin c) : Option Bool :=
  match m with
  | .packet a s => downEmission B y (some (some s)) a
  | _ => none

def PackedWrites {q c n k : ℕ} (B : BinaryWriter q c) (y : Fin n→Bool)
    (p : Packed q n k) (word : List Bool) : Prop :=
  ∃ as, read (packedStep B.machine y) p as=none ∧ emission (packedStep B.machine y) (downEmission B y) p as=word

def ScheduleWrites {q c n k : ℕ} (B : BinaryWriter q c) (y : Fin n→Bool)
    (m : Schedule c q n k) (word : List Bool) : Prop :=
  match m with
  | .choose s => PackedWrites B y (some (some s)) word
  | .packet a s => ∃ tail, PackedWrites B y (packedStep B.machine y (some (some s)) a) tail ∧
      word=(downEmission B y (some (some s)) a).toList++tail
  | .status p => PackedWrites B y p word

theorem schedule_run_sound {q c n k : ℕ} (B : BinaryWriter q c) (y : Fin n→Bool)
    {m : Schedule c q n k} {out : List Bool}
    (h : ProtocolRun (scheduleNext B y) (scheduleEmit B y) m out) : ScheduleWrites B y m out := by
  induction h with
  | @finish r a he =>
    cases r with
    | choose => cases he
    | packet => cases he
    | status p =>
      rcases p with _|(_|s)
      · exact ⟨[],rfl,rfl⟩
      · cases he
      · cases he
  | @more r m word a ha ht ih =>
    cases r with
    | choose s =>
      cases ha
      obtain ⟨tail,⟨as,hA,hO⟩,ho⟩ := ih
      exact ⟨a::as,hA,by simp only [emission,scheduleEmit,Option.toList_none,List.nil_append,hO,ho]⟩
    | packet z s =>
      cases ha
      exact ⟨word,ih,rfl⟩
    | status p =>
      rcases p with _|(_|s)
      · cases ha
      · cases ha
      · cases ha
        exact ih

private theorem halted_emission {q c n k : ℕ} (B : BinaryWriter q c) (y : Fin n→Bool) (as : List (Fin c)) :
    emission (packedStep (k:=k) B.machine y) (downEmission B y) none as=[] := by
  induction as with
  | nil => rfl
  | cons a as ih => exact ih

private theorem rejecting_read {q c n k : ℕ} (M : Program q c) (y : Fin n→Bool) (as : List (Fin c)) :
    read (packedStep (k:=k) M y) (some none) as=some none := by
  induction as with
  | nil => rfl
  | cons a as ih => exact ih

theorem packed_writes_protocol {q c n k : ℕ} (B : BinaryWriter q c) (y : Fin n→Bool)
    (any : Fin c) (p : Packed q n k) (as : List (Fin c))
    (hA : read (packedStep B.machine y) p as=none) :
    ProtocolRun (scheduleNext B y) (scheduleEmit B y) (.status p)
      (emission (packedStep B.machine y) (downEmission B y) p as) := by
  induction as generalizing p with
  | nil =>
    change p=none at hA
    subst p
    exact .finish any rfl
  | cons a as ih =>
    rcases p with _|(_|s)
    · rw [halted_emission]
      exact .finish any rfl
    · rw [rejecting_read] at hA
      contradiction
    · exact .more any rfl (.more a rfl (.more any rfl (ih _ hA)))

theorem packed_writes_choose {q c n k : ℕ} (B : BinaryWriter q c) (y : Fin n→Bool)
    (s : Live q n k) (word : List Bool) (h : PackedWrites B y (some (some s)) word) :
    ProtocolRun (scheduleNext B y) (scheduleEmit B y) (.choose s) word := by
  obtain ⟨as,hA,hO⟩ := h
  cases as with
  | nil => cases hA
  | cons a as =>
    rw [←hO]
    exact .more a rfl (.more a rfl (packed_writes_protocol B y a _ as hA))

end P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
