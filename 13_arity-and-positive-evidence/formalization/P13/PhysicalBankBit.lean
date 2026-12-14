import P13.PhysicalBitArithmeticLink
import P13.PhysicalColumnProbe

/-! A single physical command accepts a bit index, creates its
mask, divides the scratch copy, and returns the bit in control.
The caller's packed word stays in a separate read-only column
of the same bank. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)

def bankBit : Source (bitMathWidth+ProbeWidth 5) 1 :=
  link bitMath (columnProbe 5) (secondExit (nodeExit divDone)) (fun _ => (columnProbe 5).initial)

def bankBitStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    UnboundedState (controlSize (bitMathWidth+ProbeWidth 5)) n :=
  encode (mapConfig leftPC (bitMathStart i b t))

def bankBitEnd {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (f : Bool) :
    UnboundedState (controlSize (bitMathWidth+ProbeWidth 5)) n :=
  encode (mapConfig rightPC (probeBackward i b t f (Fin.last 5)))

private theorem trace_expand_bound {q c n k l : ℕ} {M : Source q c} {x : Fin n→Bool}
    {p : Config q n} {as : List (Fin c)} (H : BoundedTrace M x k p as) (Hle : k≤l) :
    BoundedTrace M x l p as := by
  induction H with
  | nil h => exact .nil (h.trans Hle)
  | cons h _ ih => exact .cons (h.trans Hle) ih

theorem compiled_bank_bit {n : ℕ} (input : Fin n→Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 8)) (j : ℕ)
    (hZ : value (column 0 ws)=0) (hI : value (column 1 ws)=j)
    (hM : value (column 2 ws)=1) (hQ : value (column 5 ws)=0) (hOne : value (column 6 ws)=1)
    (hCopy : column 3 ws=column 7 ws)
    (hFit : j < ws.length) (hl : t b=marker) (hw : Rows t (b+1) ws)
    (hr : t (b+1+8*ws.length)=marker) :
    let a := value (column 7 ws)
    let d := 2^j
    let U := 4*(8*ws.length)+3
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row 8)),
      as.length≤4*((2*j+1)*U+1+(4*(a/d)+2)*U+12) ∧
      Within (compile bankBit) input (2*(b+1+8*ws.length)+1) (bankBitStart i b t) as ∧
      read (unboundedStep (compile bankBit) input) (bankBitStart i b t) as =
        bankBitEnd i b u (a.testBit j) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column 2 out)=d ∧ value (column 3 out)=a%d ∧ value (column 5 out)=a/d ∧
      column 7 out=column 7 ws ∧ (∀ k,k≤b ∨ b+8*ws.length<k → u k=t k) := by
  let a := value (column 7 ws)
  let d := 2^j
  obtain ⟨as,u,out,hTime,hSp,hExit,hRows,hLen,hRem,hQuot,hMask,hSaved,hFrame⟩ :=
    bitMath_replay input i b t ws j hZ hI hM hQ hOne hFit hl hw hr
  rw [hCopy] at hTime hRem hQuot
  have hNonempty : out≠[] := fun h => by simp [h] at hLen; omega
  have hObs : (u (b+1+5)).2=a.testBit j := by
    cases out with
    | nil => exact (hNonempty rfl).elim
    | cons row rest =>
      cases hRows with
      | cons hRow _ =>
        have hh := hRow (5 : Fin 8)
        change u (b+1+5)=payload (row 5) at hh
        rw [hh]
        change row 5=a.testBit j
        have hp : value (column 5 (row::rest))=a/d := hQuot
        rw [column,List.map_cons,value] at hp
        rw [Nat.testBit_to_div_mod,←show d=2^j from rfl,←hp]
        cases H : row 5
        · have hMod : ((if row 5 then 1 else 0)+2*value (List.map (fun r => r 5) rest))%2=0 := by
            simp [H]
          simp [H,hMod]
        · have hMod : ((if row 5 then 1 else 0)+2*value (List.map (fun r => r 5) rest))%2=1 := by
            simp [H]
          simp [H,hMod]
  obtain ⟨hTrace,hRun⟩ := column_probe_trace input i b 5 u
  rw [hObs] at hRun
  have hTrace' := trace_expand_bound hTrace (l:=b+1+8*ws.length) (by omega)
  let resume := fun (_ : Fin bitMathWidth) => (columnProbe 5).initial
  have hStart : resumeConfig resume (bitMathEnd i b u)=probeForward i b u 0 := rfl
  obtain ⟨hAll,hRead⟩ := hExit.chain_bounded bitMath (columnProbe 5) (secondExit (nodeExit divDone))
    resume input (0 : Fin 1) hSp (hStart.symm ▸ hTrace')
  rw [hStart,hRun] at hRead
  refine ⟨expand (as++0::List.replicate 11 0),u,out,?_,hAll.expand,?_,hRows,hLen,hMask,hRem,hQuot,hSaved,hFrame⟩
  · rw [Counter.expand_length,List.length_append,List.length_cons,List.length_replicate]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hTime 12)
  · exact (read_expand _ _ _ _).trans (congrArg encode hRead)

end P13.Diagnostics.Indexed.PhysicalAdapter
