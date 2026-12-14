import P13.PhysicalInitFirstExit
import P13.PhysicalFirstExitLink

/-! Start blank, count the actual input, then advance through the
finite delimiter row and return exactly at the register bank entry.
The return leaves the completed length bank unchanged. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)
open TwoTrack.RowStride (widenN maxIndex encodeN spreadN)

def fixedAdvance (C : ℕ) : Source (C+1) 1 where
  initial := 0
  action p _ v _ :=
    if h : p.val<C then .next ⟨p.val+1,by omega⟩ v .stay .right
    else .next p v .stay .stay

def advanceExit {C : ℕ} (p : Fin (C+1)) : Bool := p.val=C

def advanceAt {C n : ℕ} (p : Fin (C+1)) (i : Fin (n+2)) (j : ℕ) (t : ℕ→Symbol) :
    Config (C+1) n := some (some (p,i,j,t))

theorem fixed_advance_replay {C n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (j fuel : ℕ)
    (t : ℕ→Symbol) (p : Fin (C+1)) (hp : p.val+fuel=C) :
    let as := List.replicate fuel (0 : Fin 1)
    FirstExit (fixedAdvance C) x advanceExit (advanceAt p i j t) as (advanceAt (Fin.last C) i (j+fuel) t) ∧
      BoundedTrace (fixedAdvance C) x (j+fuel) (advanceAt p i j t) as := by
  induction fuel generalizing p j with
  | zero =>
    have he : p=Fin.last C := Fin.ext (by simpa using hp)
    subst p
    exact ⟨.done (by simp [atExit,advanceExit,advanceAt]),.nil le_rfl⟩
  | succ k ih =>
    have hlt : p.val<C := by omega
    let next : Fin (C+1) := ⟨p.val+1,by omega⟩
    have h : TwoTrack.step (fixedAdvance C) x (advanceAt p i j t) 0=advanceAt next i (j+1) t := by
      simp [TwoTrack.step,advanceAt,fixedAdvance,hlt,next,move,moveNat,Counter.put_same]
    obtain ⟨hE,hS⟩ := ih (j+1) next (by dsimp [next]; omega)
    rw [show j+1+k=j+(k+1) by omega] at hE hS
    refine ⟨.more ?_ ?_,.cons ?_ ?_⟩
    · simp [atExit,advanceAt,advanceExit,Nat.ne_of_lt hlt]
    · rw [h]; exact hE
    · change j≤j+(k+1); omega
    · rw [h]; exact hS

abbrev EntrySize (r : ℕ) := RowStride.sizeN r 7+(2^r+1)

def lengthEntryProgram (r : ℕ) : Source (EntrySize r) 1 :=
  link (widenN Length.program r) (fixedAdvance (2^r)) (lengthExit r) (fun _ => 0)

def lengthEntryExit (r : ℕ) : Fin (EntrySize r)→Bool :=
  secondExit advanceExit

private theorem entryStepHead {q n r : ℕ} (p : Fin q) (i : Fin (n+2)) (t : ℕ→Symbol) :
    ∃ z : Fin (RowStride.sizeN r q),
      encodeN (some (some (p,i,0,t))) r=some (some (z,i,0,spreadN t r)) := by
  induction r with
  | zero => exact ⟨p,rfl⟩
  | succ r ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨(RowStride.codec _).symm (RowStride.entry z),?_⟩
    rw [encodeN,hz]
    rfl

private theorem resume_length {n r d : ℕ} (f : Fin (RowStride.sizeN r 7)→Fin (d+1))
    (i : Fin (n+2)) (t : ℕ→Symbol) (h : ∀ p,f p=0) :
    resumeConfig f (encodeN (Length.live 6 i 0 t) r)=advanceAt 0 i 0 (spreadN t r) := by
  obtain ⟨z,hz⟩ := entryStepHead (r:=r) (6 : Fin 7) i t
  change encodeN (Length.live 6 i 0 t) r=_ at hz
  rw [hz]
  simp [resumeConfig,mapConfig,advanceAt,h]

theorem blank_length_entry_first {n : ℕ} (x : Fin n→Bool) (r : ℕ) :
    let C := 2^r
    let b := C-1
    let W := Length.width n
    let i := (⟨n+1,by omega⟩ : Fin (n+2))
    ∃ (as : List (Fin 1)) (t : ℕ→Symbol) (rows : List (Row C)),
      as.length≤4^r*(n*(2*W+4)+3)+1+C ∧
      BoundedTrace (lengthEntryProgram r) x (maxIndex (W+1) r) (initial (lengthEntryProgram r)) as ∧
      FirstExit (lengthEntryProgram r) x (lengthEntryExit r) (initial (lengthEntryProgram r)) as
        (mapConfig rightPC (advanceAt (Fin.last C) i C t)) ∧
      t b=marker ∧ Rows t C rows ∧ t (C+C*rows.length)=marker ∧ rows.length=W ∧
      (∀ p : Fin C,value (column p rows)=if p.val=0 then n else 0) := by
  let C := 2^r
  let W := Length.width n
  let i : Fin (n+2) := ⟨n+1,by omega⟩
  obtain ⟨fuel,t,w,hT,hRun,hL,hFrame,hVal,hCan,_⟩ := Length.source_input_length x W (Length.fits_width n)
  have hWidth : w.length=W := by simpa only [hVal] using Length.canonical_exact_width hCan
  obtain ⟨bs,hB,hE,hS⟩ :=
    serial_length_first_exit x (initial Length.program) (Length.live 6 i 0 t)
      (List.replicate fuel 0) hRun.exec rfl
  have hFirst := widened_length_first_exit x r _ _ _ hE
  have hSpace := RowStride.bounded_expandN (hS _ hRun.space) r
  change BoundedTrace _ _ (maxIndex (W+1) r) _ _ at hSpace
  have hMax : maxIndex (W+1) r+1=C*(W+2) := RowStride.maxIndex_cells (W+1) r
  have hPos : 0<C := Nat.two_pow_pos _
  have hFit : C≤maxIndex (W+1) r := by
    rw [show W+2=(W+1)+1 by omega,Nat.mul_succ] at hMax
    have hC : C≤C*(W+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨hMoves,hMoveSpace⟩ := fixed_advance_replay x i 0 C (spreadN t r) (0 : Fin (C+1)) (by simp)
  simp only [Nat.zero_add] at hMoves hMoveSpace
  let resume := fun (_ : Fin (RowStride.sizeN r 7)) => (0 : Fin (C+1))
  have hh := resume_length resume i t (fun _ => rfl)
  obtain ⟨hTotal,_⟩ := hFirst.chain_bounded (widenN Length.program r) (fixedAdvance C) (lengthExit r)
    resume x (0 : Fin 1) hSpace (hh.symm ▸ hMoveSpace.mono hFit)
  have hAll := linked_first_exit (widenN Length.program r) (fixedAdvance C) (lengthExit r)
    advanceExit resume x (0 : Fin 1) hFirst (hh.symm ▸ hMoves)
  rw [RowStride.encodeN_initial] at hTotal hAll
  refine ⟨RowStride.expandN bs r++0::List.replicate C 0,spreadN t r,lengthRows C w,?_,
    hTotal,hAll,?_,?_,?_,(lengthRows_length _ _).trans hWidth,?_⟩
  · rw [List.length_append,List.length_cons,List.length_replicate,RowStride.expandN_length]
    have hB' : bs.length≤fuel := by simpa only [List.length_replicate] using hB
    have H := Nat.mul_le_mul_left (4^r) (hB'.trans hT)
    change 4^r*bs.length+(C+1)≤4^r*(n*(2*W+4)+3)+1+C
    omega
  · have z := RowStride.observe t r 0 (C-1) (show C-1<2^r by omega)
    simp only [Nat.mul_zero,Nat.zero_add,hL] at z
    rw [z]
    split <;> rfl
  · apply lengthRows_replay
    intro j p
    rw [show C+C*j.val+p.val=C*(j.val+1)+p.val by rw [Nat.mul_succ,Nat.add_comm C]]
    exact (RowStride.observe t r (j.val+1) p.val p.isLt).trans (by
      rw [Nat.add_comm j.val 1,RowStride.bits_at hFrame.bits j]; split <;> rfl)
  · rw [lengthRows_length,show C+C*w.length=C*(w.length+1) by rw [Nat.mul_succ,Nat.add_comm C]]
    have z := RowStride.observe t r (w.length+1) 0 hPos
    simpa only [Nat.add_zero,if_true,Nat.add_comm w.length 1,hFrame.delimiter] using z
  · intro p
    rw [lengthRows_value,hVal]

private theorem initFirstRead {q c n : ℕ} {M : Source q c} {x : Fin n→Bool}
    {stop : Fin q→Bool} {s u : Config q n} {as : List (Fin c)}
    (h : FirstExit M x stop s as u) : read (TwoTrack.step M x) s as=u := by
  induction h with
  | done => rfl
  | more _ _ ih => exact ih

theorem compiled_blank_length_entry {n : ℕ} (x : Fin n→Bool) (r : ℕ) :
    let C := 2^r
    let b := C-1
    let W := Length.width n
    let i := (⟨n+1,by omega⟩ : Fin (n+2))
    let M := compile (lengthEntryProgram r)
    ∃ (as : List (Fin 1)) (t : ℕ→Symbol) (rows : List (Row C)),
      as.length≤4*(4^r*(n*(2*W+4)+3)+1+C) ∧
      Within M x (2*maxIndex (W+1) r+1) (unboundedStart M) as ∧
      read (unboundedStep M x) (unboundedStart M) as=
        encode (mapConfig (rightPC (q:=RowStride.sizeN r 7)) (advanceAt (Fin.last C) i C t)) ∧
      t b=marker ∧ Rows t C rows ∧ t (C+C*rows.length)=marker ∧ rows.length=W ∧
      (∀ p : Fin C,value (column p rows)=if p.val=0 then n else 0) := by
  obtain ⟨as,t,rows,hT,hS,hE,hLeft,hRows,hRight,hWidth,hVal⟩ := blank_length_entry_first x r
  refine ⟨expand as,t,rows,?_,?_,?_,hLeft,hRows,hRight,hWidth,hVal⟩
  · rw [Counter.expand_length]
    exact Nat.mul_le_mul_left _ hT
  · simpa only [TwoTrack.encode_initial] using hS.expand
  · rw [←TwoTrack.encode_initial]
    exact (read_expand _ _ _ _).trans (congrArg encode (initFirstRead hE))

end P13.Diagnostics.Indexed.PhysicalAdapter
