import P13.PhysicalQueryReturn
import P13.PhysicalPairMatch

/-! A callable physical one-letter pair query. It writes the result
from two literal transition-table cell reads into a caller register
and restores the actual input head before returning. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def letterOracle {C : ℕ} (e : Fin CellWorkSize↪Fin C) (r s zero one output : Fin C) : AlignedRoutine :=
  boolQueryCall (pairMatch e r s) pairMatchExit pairMatchResult zero one output

def letterCallDebit (C rows n m w p q a : ℕ) : ℕ :=
  let p₀ := (p*m+a)*w
  let q₀ := (q*m+a)*w
  let W := 4*(C*rows)+3
  let body := wideCellDebit C rows w p₀ a p 0+1+
    (2*W+1+wideCellDebit C rows w q₀ a q (p₀+w+1))+1+(2*(4*(C*rows)+2)+3)
  body+1+(n*(m*w)+5+1+W)

theorem letter_oracle_prefix_first {C inputN n m w : ℕ} (e : Fin CellWorkSize↪Fin C) (r s zero one output : Fin C)
    (hROut : r∉Set.range e) (hSOut : s∉Set.range e) (hZeroOut : zero∉Set.range e)
    (hOneOut : one∉Set.range e) (h : n≤2^w) (d : Fin n→Fin m→Fin n) (x : Fin inputN→Bool) (table : DensePrefix x w d)
    (p q U V : Fin n) (a : Fin m) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hWpos : 0<w) (hZ : value (column (e 0) ws)=0)
    (hA : value (column (e 9) ws)=a.val) (hP : value (column (e 10) ws)=p.val)
    (hW : value (column (e 11) ws)=w) (hOne : value (column (e 12) ws)=1)
    (hQ : value (column (e 13) ws)=q.val) (hStride : value (column (e 5) ws)=m*w)
    (hR : value (column r ws)=U.val) (hS : value (column s ws)=V.val)
    (hConstZ : value (column zero ws)=0) (hConstO : value (column one ws)=1)
    (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    ∃ u out, AlignedRun (letterOracle e r s zero one output) x 0 (b+1) (b+1+C*ws.length)
      (letterCallDebit C ws.length n m w p.val q.val a.val) t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column output out)=(if pairStep d (p,q) a=(U,V) then 1 else 0) ∧
      (∀ k,k∉Set.range e → k≠output → column k out=column k ws) ∧
      u b=marker ∧ u (b+1+C*ws.length)=marker := by
  let f := decide (d p a≠U)
  let g := decide (d q a≠V)
  obtain ⟨as,u,mid,i,hA,hAS,hAE,hResult,hMid,hLen,hKeep,_,_,_,hLeft,hRight,hJ⟩ :=
    pair_match_prefix_first e r s hROut hSOut h d x table p q U V a 0 b t ws hWpos hZ hA hP hW hOne hQ hStride hR hS
      hFit hCap hl hw hr
  have hRight' : u (b+1+C*mid.length)=marker := by rw [hLen]; exact hRight
  have hAM : as.length≤
      wideCellDebit C mid.length w ((p.val*m+a.val)*w) a.val p.val 0+1+
        (2*(4*(C*mid.length)+3)+1+wideCellDebit C mid.length w ((q.val*m+a.val)*w) a.val q.val
          ((p.val*m+a.val)*w+w+1))+1+(2*(4*(C*mid.length)+2)+3) := by
    rw [hLen]
    exact hA
  have hSpace : BoundedTrace (pairMatch e r s) x (b+1+C*mid.length)
      (alignedAt (pairMatch e r s).initial 0 (b+1) t) as := by
    rw [hLen]
    exact hAS
  have hExit : FirstExit (pairMatch e r s) x pairMatchExit
      (alignedAt (pairMatch e r s).initial 0 (b+1) t) as (alignedAt (pairMatchReturnPC (C:=C) f g) i b u) := hAE
  have hFlag : pairMatchResult (pairMatchReturnPC (C:=C) f g)=
      decide (pairStep d (p,q) a=(U,V)) := hResult
  obtain ⟨z,out,hRun,hOut,hLen',hVal,hFrame,hL,hR⟩ :=
    bool_query_return_at (pairMatch e r s) pairMatchExit pairMatchResult zero one output x
      b _ t u mid (pairMatchReturnPC f g) i as hAM hSpace hExit
      ((congrArg value (hKeep zero hZeroOut)).trans hConstZ)
      ((congrArg value (hKeep one hOneOut)).trans hConstO) hLeft hMid hRight'
  rw [hLen] at hRun hLen' hR
  rw [hFlag] at hVal
  have hi : i.val≤n*(m*w)+1 := by
    rw [hJ]
    exact Nat.add_le_add_right (transition_cell_end q a) 1
  refine ⟨z,out,hRun.weaken_debit (by unfold letterCallDebit; dsimp only; omega),hOut,hLen',?_,?_,hL,hR⟩
  · simpa only [decide_eq_true_eq] using hVal
  · intro k hk hko
    exact (hFrame k hko).trans (hKeep k hk)

theorem letter_oracle_first {C n m w : ℕ} (e : Fin CellWorkSize↪Fin C) (r s zero one output : Fin C)
    (hROut : r∉Set.range e) (hSOut : s∉Set.range e) (hZeroOut : zero∉Set.range e)
    (hOneOut : one∉Set.range e) (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (p q U V : Fin n) (a : Fin m) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hWpos : 0<w) (hZ : value (column (e 0) ws)=0)
    (hA : value (column (e 9) ws)=a.val) (hP : value (column (e 10) ws)=p.val)
    (hW : value (column (e 11) ws)=w) (hOne : value (column (e 12) ws)=1)
    (hQ : value (column (e 13) ws)=q.val) (hStride : value (column (e 5) ws)=m*w)
    (hR : value (column r ws)=U.val) (hS : value (column s ws)=V.val)
    (hConstZ : value (column zero ws)=0) (hConstO : value (column one ws)=1)
    (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    ∃ u out, AlignedRun (letterOracle e r s zero one output) (raw h d) 0 (b+1) (b+1+C*ws.length)
      (letterCallDebit C ws.length n m w p.val q.val a.val) t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column output out)=(if pairStep d (p,q) a=(U,V) then 1 else 0) ∧
      (∀ k,k∉Set.range e → k≠output → column k out=column k ws) ∧
      u b=marker ∧ u (b+1+C*ws.length)=marker := by
  exact letter_oracle_prefix_first e r s zero one output hROut hSOut hZeroOut hOneOut h d (raw h d) (raw_dense_prefix h d)
    p q U V a b t ws hWpos hZ hA hP hW hOne hQ hStride hR hS hConstZ hConstO hFit hCap hl hw hr

end P13.Diagnostics.Indexed.PhysicalAdapter
