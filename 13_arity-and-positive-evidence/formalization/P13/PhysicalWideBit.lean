import P13.PhysicalWideBitMath
import P13.PhysicalProbeExit

/-! Physical indexed work-bit observation inside a wide bank.
A protected target can occupy any column outside the selected
source sub-bank. Only the mask and scratch arithmetic are used. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)

abbrev WideBitSize {C : ℕ} (sel : Fin 8↪Fin C) := WideBitMathSize C+ProbeWidth (sel 5).val

def wideBit {C : ℕ} (sel : Fin 8↪Fin C) : Source (WideBitSize sel) 1 :=
  link (wideBitMath sel) (columnProbe (sel 5).val) (secondExit (nodeExit divDone))
    (fun _ => (columnProbe (sel 5).val).initial)

def wideBitExit {C : ℕ} (sel : Fin 8↪Fin C) : Fin (WideBitSize sel)→Bool :=
  secondExit (probeExit (sel 5).val)

def wideBitStart {C n : ℕ} (sel : Fin 8↪Fin C) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    Config (WideBitSize sel) n := mapConfig leftPC (wideBitMathStart sel i b t)

def wideBitEnd {C n : ℕ} (sel : Fin 8↪Fin C) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (old : Bool) :
    Config (WideBitSize sel) n :=
  mapConfig rightPC (probeBackward i b t old (Fin.last (sel 5).val))

theorem wide_bit_first {C n : ℕ} (sel : Fin 8↪Fin C) (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (j : ℕ)
    (hZ : value (column (sel 0) ws)=0) (hI : value (column (sel 1) ws)=j)
    (hM : value (column (sel 2) ws)=1) (hQ : value (column (sel 5) ws)=0)
    (hOne : value (column (sel 6) ws)=1) (hCopy : column (sel 3) ws=column (sel 7) ws)
    (hFit : j<ws.length) (hl : t b=marker) (hw : Rows t (b+1) ws)
    (hr : t (b+1+C*ws.length)=marker) :
    let a := value (column (sel 7) ws)
    let d := 2^j
    let U := 4*(C*ws.length)+3
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)),
      as.length≤(2*j+1)*U+1+(4*(a/d)+2)*U+2*(sel 5).val+2 ∧
      BoundedTrace (wideBit sel) x (b+1+C*ws.length) (wideBitStart sel i b t) as ∧
      FirstExit (wideBit sel) x (wideBitExit sel) (wideBitStart sel i b t) as
        (wideBitEnd sel i b u (a.testBit j)) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column (sel 2) out)=d ∧
      column (sel 7) out=column (sel 7) ws ∧
      (∀ p,p∉Set.range sel→column p out=column p ws) ∧
      (∀ p,p≤b ∨ b+C*ws.length<p→u p=t p) := by
  let a := value (column (sel 7) ws)
  let d := 2^j
  let k := (sel 5).val
  obtain ⟨as,u,out,hTime,hS,hExit,hRows,hLen,_,hQuot,hMask,hWord,hKeep,hFrame⟩ :=
    wide_bit_math_first sel x i b t ws j hZ hI hM hQ hOne hFit hl hw hr
  rw [hCopy] at hTime hQuot
  have hN : out≠[] := fun he => by simp [he] at hLen; omega
  have hObs : (u (b+1+k)).2=a.testBit j := by
    cases out with
    | nil => exact (hN rfl).elim
    | cons row rows =>
      cases hRows with
      | cons hFirst hRest =>
        have hp := hFirst (sel 5)
        rw [hp]
        change row (sel 5)=a.testBit j
        have hQ' : value (column (sel 5) (row::rows))=a/d := hQuot
        rw [column,List.map_cons,value] at hQ'
        rw [Nat.testBit_to_div_mod,←show d=2^j from rfl,←hQ']
        cases E : row (sel 5)
        · have hMod : ((if row (sel 5) then 1 else 0)+2*value (List.map (fun r => r (sel 5)) rows))%2=0 := by
            simp [E]
          simp [E,hMod]
        · have hMod : ((if row (sel 5) then 1 else 0)+2*value (List.map (fun r => r (sel 5)) rows))%2=1 := by
            simp [E]
          simp [E,hMod]
  have hT := (column_probe_trace x i b k u).1
  have hExit' := probe_first_exit x i b k u
  rw [hObs] at hExit'
  have hk : k≤C*ws.length := by
    have h₀ : k<C := (sel 5).isLt
    exact h₀.le.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hT' := hT.mono (l:=b+1+C*ws.length) (by omega)
  let up := fun (_ : Fin (WideBitMathSize C)) => (columnProbe k).initial
  have hUp : resumeConfig up (wideBitMathEnd sel i b u)=probeForward i b u 0 := rfl
  obtain ⟨hAll,_⟩ := hExit.chain_bounded (wideBitMath sel) (columnProbe k) (secondExit (nodeExit divDone))
    up x (0 : Fin 1) hS (hUp.symm ▸ hT')
  have hAllE := linked_first_exit (wideBitMath sel) (columnProbe k) (secondExit (nodeExit divDone))
    (probeExit k) up x (0 : Fin 1) hExit (hUp.symm ▸ hExit')
  refine ⟨as++0::List.replicate (2*k+1) 0,u,out,?_,hAll,hAllE,hRows,hLen,hMask,hWord,hKeep,hFrame⟩
  simp only [List.length_append,List.length_cons,List.length_replicate]
  change as.length+(2*k+1+1)≤(2*j+1)*(4*(C*ws.length)+3)+1+
    (4*(a/d)+2)*(4*(C*ws.length)+3)+2*k+2
  change as.length≤(2*j+1)*(4*(C*ws.length)+3)+1+(4*(a/d)+2)*(4*(C*ws.length)+3) at hTime
  omega

end P13.Diagnostics.Indexed.PhysicalAdapter
