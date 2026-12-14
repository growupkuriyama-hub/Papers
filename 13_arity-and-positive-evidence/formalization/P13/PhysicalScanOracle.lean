import P13.PhysicalAlphabetScan
import P13.PhysicalLetterOracle

/-! The full alphabet query is an actual aligned callable routine:
it writes its result to a caller column and restores both heads. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def retreatOne : Source 2 1 :=
  ⟨0,fun _ _ bit _ => .next 1 bit .stay .left⟩

def retreatExit (k : Fin 2) : Bool := k==1

theorem retreat_one_first {n cap : ℕ} (x : Fin n→Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ→Symbol) (hb : b+1≤cap) :
    FirstExit retreatOne x retreatExit (alignedAt 0 i (b+1) t) [0] (alignedAt 1 i b t) ∧
      BoundedTrace retreatOne x cap (alignedAt 0 i (b+1) t) [0] := by
  have h : TwoTrack.step retreatOne x (alignedAt 0 i (b+1) t) 0=alignedAt 1 i b t := by
    simp [retreatOne,TwoTrack.step,alignedAt,move,moveNat,Counter.put_same]
  refine ⟨.more rfl (by rw [h]; exact .done rfl),.cons hb ?_⟩
  rw [h]
  exact .nil (by change b≤cap; omega)

def startAlignedScan {C : ℕ} (e : Fin CellWorkSize↪Fin C) (saved r s : Fin C) :
    Source (2+TryLetterSize C) 1 :=
  link retreatOne (alphabetScan e saved r s) retreatExit (fun _ => (alphabetScan e saved r s).initial)

def scanOracle {C : ℕ} (e : Fin CellWorkSize↪Fin C) (saved r s zero one output : Fin C) : AlignedRoutine :=
  boolQueryCall (startAlignedScan e saved r s) (secondExit scanStop) (secondExit (secondExit (secondExit pairMatchResult))) zero one output

def scanCallDebit (C rows n m w : ℕ) : ℕ :=
  2+(m+1)*(scanStepDebit C rows n m w+1)+1+(n*(m*w)+5+1+(4*(C*rows)+3))

theorem scan_oracle_first {C n m w : ℕ} (e : Fin CellWorkSize↪Fin C)
    (saved r s zero one output : Fin C)
    (hSaved : saved∉Set.range e) (hROut : r∉Set.range e) (hSOut : s∉Set.range e)
    (hZeroOut : zero∉Set.range e) (hOneOut : one∉Set.range e)
    (h : n≤2^w) (d : Fin n→Fin m→Fin n) (p q U V : Fin n)
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hWpos : 0<w) (hZ : value (column (e 0) ws)=0) (hCnt : value (column (e 9) ws)=m)
    (hP : value (column saved ws)=p.val) (hW : value (column (e 11) ws)=w)
    (hOne : value (column (e 12) ws)=1) (hQ : value (column (e 13) ws)=q.val)
    (hStride : value (column (e 5) ws)=m*w)
    (hR : value (column r ws)=U.val) (hS : value (column s ws)=V.val)
    (hConstZ : value (column zero ws)=0) (hConstO : value (column one ws)=1)
    (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    ∃ u out, AlignedRun (scanOracle e saved r s zero one output) (raw h d) 0 (b+1) (b+1+C*ws.length)
      (scanCallDebit C ws.length n m w) t u ∧ Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column output out)=(if seek (fun a => decide (pairStep d (p,q) a=(U,V))) m then 1 else 0) ∧
      (∀ k,k∉Set.range e → k≠output → column k out=column k ws) ∧
      u b=marker ∧ u (b+1+C*ws.length)=marker := by
  obtain ⟨as,pc,i,u,mid,hT,hAS,hAE,hRes,hMid,hLen,hKeep,hL,hR'⟩ :=
    alphabet_scan_physical_framed e saved r s hSaved hROut hSOut h d p q U V
      m le_rfl 0 b t ws hWpos hZ hCnt hP hW hOne hQ hStride hR hS hFit hCap hl hw hr
  have hEnd : u (b+1+C*mid.length)=marker := by rw [hLen]; exact hR'
  have hSpace : BoundedTrace (alphabetScan e saved r s) (raw h d) (b+1+C*mid.length)
      (tryLetterStart 0 b t) as := by
    rw [hLen]
    exact hAS
  obtain ⟨hFirst,hFirstSpace⟩ :=
    retreat_one_first (raw h d) 0 b t (show b+1≤b+1+C*mid.length by omega)
  let up := fun (_ : Fin 2) => (alphabetScan e saved r s).initial
  have hJoin : resumeConfig up (alignedAt 1 (n:=n*(m*w)) 0 b t)=tryLetterStart 0 b t := rfl
  obtain ⟨hBoth,_⟩ := hFirst.chain_bounded retreatOne (alphabetScan e saved r s) retreatExit up
    (raw h d) (0 : Fin 1) hFirstSpace (hJoin.symm ▸ hSpace)
  have hBothE := linked_first_exit retreatOne (alphabetScan e saved r s) retreatExit scanStop up
    (raw h d) (0 : Fin 1) hFirst (hJoin.symm ▸ hAE)
  have hDebit : ([0,0]++as).length≤2+(m+1)*(scanStepDebit C mid.length n m w+1) := by
    rw [hLen]
    simpa only [List.length_append,List.length_cons,List.length_nil] using Nat.add_le_add_left hT 2
  obtain ⟨z,out,hRun,hOut,hLen',hResult,hFrame,hLeft,hRight⟩ :=
    bool_query_return (startAlignedScan e saved r s) (secondExit scanStop)
      (secondExit (secondExit (secondExit pairMatchResult)))
      zero one output (raw h d) b _ t u mid (rightPC pc) i ([0,0]++as) hDebit hBoth hBothE
      ((congrArg value (hKeep zero hZeroOut)).trans hConstZ)
      ((congrArg value (hKeep one hOneOut)).trans hConstO)
      hL hMid hEnd
  rw [hLen] at hRun hLen' hRight
  change secondExit (secondExit pairMatchResult) pc=seek (fun a => decide (pairStep d (p,q) a=(U,V))) m at hRes
  simp only [secondExit,rightPC,Equiv.symm_apply_apply] at hRes hResult
  rw [hRes] at hResult
  exact ⟨z,out,hRun,hOut,hLen',hResult,(fun k hk hko => (hFrame k hko).trans (hKeep k hk)),hLeft,hRight⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
