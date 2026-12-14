import P13.PhysicalWriteOnlyOutput
import P13.PhysicalWideBit
import P13.PhysicalCounting.DiagnosticFixedPadding

/-! A single addressed bank bit is physically written to the output
channel. Scratch may change, but the saved value and unrelated
registers remain available for the next bit. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)

def bitForWrite {C : ℕ} (sel : Fin 8↪Fin C) (p : Fin (WideBitSize sel)) : Bool :=
  match finSumFinEquiv.symm p with
  | .inl _ => false
  | .inr q => probeFlag (sel 5).val q

def bitForWritePC (b : Bool) : Fin 3 := if b then 1 else 0

def bitWriteOnce : Source 3 1 := ⟨0,fun _ _ v _ => .next 2 v .stay .stay⟩

def writeWideBit {C : ℕ} (sel : Fin 8↪Fin C) : SourceWriter (WideBitSize sel+3) 1 where
  machine := link (wideBit sel) bitWriteOnce (wideBitExit sel) (bitForWritePC ∘ bitForWrite sel)
  emit p _ _ _ :=
    match finSumFinEquiv.symm p with
    | .inl _ => none
    | .inr q => if q=2 then none else some (q=1)

def writeWideBitExit {C : ℕ} (sel : Fin 8↪Fin C) : Fin (WideBitSize sel+3)→Bool :=
  secondExit (fun p => p=2)

private theorem writeWideBit_silent_left {C N : ℕ} (sel : Fin 8↪Fin C) (x : Fin N→Bool)
    (p : Config (WideBitSize sel) N) (a : Fin 1) :
    (writeWideBit sel).outputAt x (mapConfig leftPC p) a=none := by
  rcases p with _|(_|⟨pc,i,j,t⟩) <;> simp [writeWideBit,SourceWriter.outputAt,mapConfig,leftPC]

private theorem writeWideBit_no_early_output {C N : ℕ} (sel : Fin 8↪Fin C) (x : Fin N→Bool)
    {p u : Config (WideBitSize sel) N} {as : List (Fin 1)}
    (h : BeforeExit (wideBit sel) x (wideBitExit sel) p as u) :
    emission (TwoTrack.step (writeWideBit sel).machine x) ((writeWideBit sel).outputAt x)
      (mapConfig leftPC p) as=[] := by
  induction h with
  | nil => rfl
  | @cons p a as u hBefore h ih =>
    rw [emission,writeWideBit_silent_left]
    have hs := link_first_step (wideBit sel) bitWriteOnce (wideBitExit sel)
      (bitForWritePC ∘ bitForWrite sel) x p a hBefore
    change TwoTrack.step (writeWideBit sel).machine x (mapConfig leftPC p) a=
      mapConfig leftPC (TwoTrack.step (wideBit sel) x p a) at hs
    rw [hs,ih]
    rfl

private theorem bitForWrite_ready {C N : ℕ} (sel : Fin 8↪Fin C) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (f : Bool) :
    resumeConfig (bitForWritePC ∘ bitForWrite sel) (wideBitEnd sel i b t f)=bankAt (bitForWritePC f) i (b+1) t := by
  cases f <;> simp [wideBitEnd,probeBackward,bitForWritePC,bitForWrite,probeFlag_back,
    resumeConfig,mapConfig,rightPC,bankAt,Function.comp_def]

theorem physical_write_work_bit_first {C N : ℕ} (sel : Fin 8↪Fin C) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (j : ℕ)
    (hZ : value (column (sel 0) ws)=0) (hI : value (column (sel 1) ws)=j)
    (hM : value (column (sel 2) ws)=1) (hQ : value (column (sel 5) ws)=0)
    (hOne : value (column (sel 6) ws)=1) (hCopy : column (sel 3) ws=column (sel 7) ws)
    (hFit : j<ws.length) (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+C*ws.length)=marker) :
    let W := writeWideBit sel
    let p := mapConfig leftPC (wideBitStart sel i b t)
    let cap := b+1+C*ws.length
    let word := value (column (sel 7) ws)
    let U := 4*(C*ws.length)+3
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)),
      as.length≤(2*j+1)*U+1+(4*(word/2^j)+2)*U+2*(sel 5).val+4 ∧
      FirstExit W.machine x (writeWideBitExit sel) p as (mapConfig rightPC (bankAt 2 i (b+1) u)) ∧
      BoundedTrace W.machine x cap p as ∧
      emission (TwoTrack.step W.machine x) (W.outputAt x) p as=[word.testBit j] ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      column (sel 7) out=column (sel 7) ws ∧
      (∀ k,k∉Set.range sel → column k out=column k ws) ∧
      u b=marker ∧ u cap=marker := by
  let W := writeWideBit sel
  let src := wideBit sel
  let resume := bitForWritePC ∘ bitForWrite sel
  let cap := b+1+C*ws.length
  let word := value (column (sel 7) ws)
  let flag := word.testBit j
  obtain ⟨as,u,out,hTime,hB,hE,hData,hLen,_,hWord,hKeep,hFrame⟩ :=
    wide_bit_first sel x i b t ws j hZ hI hM hQ hOne hCopy hFit hL hRows hR
  let middle := wideBitEnd sel i b u flag
  have hResume : resumeConfig resume middle=bankAt (bitForWritePC flag) i (b+1) u :=
    bitForWrite_ready sel i b u flag
  have hb : b+1≤cap := by dsimp [cap]; omega
  have hSub : TwoTrack.step bitWriteOnce x (bankAt (bitForWritePC flag) i (b+1) u) 0=bankAt 2 i (b+1) u := by
    simp [TwoTrack.step,bitWriteOnce,bankAt,move,moveNat,Counter.put_same]
  have shortExit : FirstExit bitWriteOnce x (fun z => z=2) (bankAt (bitForWritePC flag) i (b+1) u)
      [0] (bankAt 2 i (b+1) u) := by
    refine .more (by cases flag <;> rfl) ?_
    rw [hSub]
    exact .done rfl
  have shortBound : BoundedTrace bitWriteOnce x cap (bankAt (bitForWritePC flag) i (b+1) u) [0] :=
    .cons hb (hSub.symm ▸ .nil hb)
  have hExit := linked_first_exit src bitWriteOnce (wideBitExit sel) (fun z => z=2) resume x
    (0 : Fin 1) hE (hResume.symm ▸ shortExit)
  obtain ⟨hSpace,_⟩ := hE.chain_bounded src bitWriteOnce (wideBitExit sel) resume x (0 : Fin 1)
    hB (hResume.symm ▸ shortBound)
  have hRead := link_first_replay src bitWriteOnce (wideBitExit sel) resume x hE
  have hSwitch := link_switch src bitWriteOnce (wideBitExit sel) resume x middle 0 hE.at_end
  rw [hResume] at hSwitch
  have hStep : TwoTrack.step W.machine x (mapConfig leftPC middle) 0=
      mapConfig rightPC (bankAt (bitForWritePC flag) i (b+1) u) := hSwitch
  have hOut : emission (TwoTrack.step W.machine x) (W.outputAt x)
      (mapConfig leftPC (wideBitStart sel i b t)) (as++[0,0])=[flag] := by
    rw [emission_append,writeWideBit_no_early_output sel x hE.before]
    change _ ++ emission _ _ (read (TwoTrack.step (link src bitWriteOnce (wideBitExit sel) resume) x)
      (mapConfig leftPC (wideBitStart sel i b t)) as) [0,0]=_
    rw [hRead,emission,writeWideBit_silent_left,hStep]
    cases hFlag : flag <;> simp [W,writeWideBit,SourceWriter.outputAt,mapConfig,rightPC,bankAt,bitForWritePC,hFlag,emission]
  have hLast : b+C*ws.length<b+1+C*ws.length := by omega
  refine ⟨as++[0,0],u,out,?_,hExit,hSpace,hOut,hData,hLen,hWord,hKeep,
    (hFrame b (.inl le_rfl)).trans hL,(hFrame (b+1+C*ws.length) (.inr hLast)).trans hR⟩
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega


theorem binary_write_work_bit {C N : ℕ} (sel : Fin 8↪Fin C) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (j : ℕ)
    (hZ : value (column (sel 0) ws)=0) (hI : value (column (sel 1) ws)=j)
    (hM : value (column (sel 2) ws)=1) (hQ : value (column (sel 5) ws)=0)
    (hOne : value (column (sel 6) ws)=1) (hCopy : column (sel 3) ws=column (sel 7) ws)
    (hFit : j<ws.length) (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+C*ws.length)=marker) :
    let M := compileWriter (writeWideBit sel)
    let p := encode (mapConfig leftPC (wideBitStart sel i b t) : Config (WideBitSize sel+3) N)
    let cap := 2*(b+1+C*ws.length)+1
    let word := value (column (sel 7) ws)
    let U := 4*(C*ws.length)+3
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)),
      as.length≤4*((2*j+1)*U+1+(4*(word/2^j)+2)*U+2*(sel 5).val+4) ∧
      Within M.machine x cap p as ∧
      read (unboundedStep M.machine x) p as=encode (mapConfig rightPC (bankAt 2 i (b+1) u)) ∧
      emission (unboundedStep M.machine x) (M.outputAt x) p as=[word.testBit j] ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      column (sel 7) out=column (sel 7) ws ∧
      (∀ k,k∉Set.range sel → column k out=column k ws) ∧
      u b=marker ∧ u (b+1+C*ws.length)=marker := by
  obtain ⟨as,u,out,hTime,hE,hB,hOut,hRows',hLen,hWord,hKeep,hl,hr⟩ :=
    physical_write_work_bit_first sel x i b t ws j hZ hI hM hQ hOne hCopy hFit hL hRows hR
  obtain ⟨hSp,hRun,hWrite⟩ := replay_writer_first_exit (writeWideBit sel) x (writeWideBitExit sel) hE hB hOut
  refine ⟨TwoTrack.expand as,u,out,?_,hSp,hRun,hWrite,hRows',hLen,hWord,hKeep,hl,hr⟩
  rw [Counter.expand_length]
  exact Nat.mul_le_mul_left 4 hTime

end P13.Diagnostics.Indexed.PhysicalAdapter
