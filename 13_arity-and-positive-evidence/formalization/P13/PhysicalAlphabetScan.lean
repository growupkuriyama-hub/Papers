import P13.PhysicalTryLetter
import P13.PhysicalLoopExit
import P13.PhysicalDecodeOrdinal
import P13.PhysicalSerial

/-! The deterministic alphabet scan used by the diagnostic
configuration graph. Each iteration computes the actual table-pair
predicate. On a miss the physical controller restarts, with a smaller
stored counter. The first matching letter or exhaustion is the only
public return. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def scanAgain {C : ℕ} : Fin (TryLetterSize C)→Bool :=
  secondExit (secondExit (fun p => pairMatchExit p && !pairMatchResult p))

def scanStop {C : ℕ} : Fin (TryLetterSize C)→Bool :=
  outcomeExit armEmpty (secondExit (fun p => pairMatchExit p && pairMatchResult p))

def scanResult {C n : ℕ} (p : Config (TryLetterSize C) n) : Bool :=
  atExit (secondExit (secondExit pairMatchResult)) p

def alphabetScan {C : ℕ} (e : Fin CellWorkSize↪Fin C) (saved r s : Fin C) : Source (TryLetterSize C) 1 :=
  looping (tryLetter e saved r s) scanAgain

theorem scan_exit_split {C : ℕ} (p : Fin (TryLetterSize C)) :
    tryLetterExit p=(scanAgain p || scanStop p) := by
  unfold tryLetterExit scanAgain scanStop secondExit outcomeExit
  cases h :
    (finSumFinEquiv (m:=ScanArmSize C) (n:=TryTailSize C)).symm p with
  | inl u => simp [h]
  | inr u =>
    simp only [h]
    cases hu : (finSumFinEquiv (m:=TryRestoreSize C) (n:=PairMatchSize C)).symm u with
    | inl k => simp [hu]
    | inr k => cases H₁ : pairMatchExit k <;> cases H₂ : pairMatchResult k <;> simp [hu,H₁,H₂]

theorem scan_empty_return {C n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    atExit (scanAgain (C:=C)) (tryLetterEmpty i b t)=false ∧
      atExit (scanStop (C:=C)) (tryLetterEmpty i b t)=true ∧
      scanResult (tryLetterEmpty (C:=C) i b t)=false := by
  unfold scanAgain scanStop scanResult tryLetterEmpty
  rw [exit_left_false,outcome_left,exit_left_false]
  exact ⟨rfl,(arm_outcome_flag true i b t).2,rfl⟩

theorem scan_label_return {C n : ℕ} (f g : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol)
    (h : atExit (tryLetterExit (C:=C)) (tryLetterEnd f g i b t)=true) :
    atExit (scanAgain (C:=C)) (tryLetterEnd f g i b t)=(f || g) ∧
      atExit (scanStop (C:=C)) (tryLetterEnd f g i b t)= !(f || g) ∧
      scanResult (tryLetterEnd (C:=C) f g i b t)= !(f || g) := by
  unfold tryLetterExit tryLetterEnd at h
  rw [outcome_right,exit_right_exact] at h
  unfold scanAgain scanStop scanResult tryLetterEnd
  rw [exit_right_exact,exit_right_exact,outcome_right,exit_right_exact,exit_right_exact,exit_right_exact]
  have he := pair_match_return (C:=C) f g i b t
  change atExit (fun p => pairMatchExit p && !pairMatchResult p) (pairMatchEnd f g i b t) =
    (f || g) ∧ atExit (fun p => pairMatchExit p && pairMatchResult p) (pairMatchEnd f g i b t) =
    !(f || g) ∧ atExit pairMatchResult (pairMatchEnd f g i b t)= !(f || g)
  rcases H : pairMatchEnd (C:=C) f g i b t with _|(_|⟨pc,j,k,u⟩)
  · simp [H,atExit] at h
  · simp [H,atExit] at h
  · simp only [H,pairMatchConfigResult,atExit] at h he
    simp [H,atExit,h,he]

private theorem scan_restart {C n : ℕ} (e : Fin CellWorkSize↪Fin C) (saved r s : Fin C)
    (f g : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    restartAt (tryLetter e saved r s) (tryLetterEnd f g i b t)=tryLetterStart i b t := by
  rfl

def scanStepDebit (C rows n m w : ℕ) : ℕ :=
  let W := 4*(C*rows)+3
  let N := n*(m*w)
  let Tc := wideCellDebit C rows w N m n (N+1)
  (W+1)+1+(W+2)+1+(Tc+1+(2*W+1+Tc))+1+(2*(4*(C*rows)+2)+3)

private theorem cell_debit_le {C rows w p q a b i j u v : ℕ}
    (hp : p≤q) (ha : a≤b) (hi : i≤j) (hu : u≤v) :
    wideCellDebit C rows w p a u i≤wideCellDebit C rows w q b v j := by
  unfold wideCellDebit
  let W := 4*(C*rows)+3
  have A : (2*a+1)*W≤(2*b+1)*W := Nat.mul_le_mul_right _ (by omega)
  have B : (2*u+1)*W≤(2*v+1)*W := Nat.mul_le_mul_right _ (by omega)
  have D : (p+2)*W≤(q+2)*W := Nat.mul_le_mul_right _ (by omega)
  change 6*W+1+((2*a+1)*W+1+((2*u+1)*W+1+(4*(C*rows)+i+7+(p+2)*W+3+(3*w+1)*W)))≤
    6*W+1+((2*b+1)*W+1+((2*v+1)*W+1+(4*(C*rows)+j+7+(q+2)*W+3+(3*w+1)*W)))
  omega

def tryEmptyPC {C : ℕ} : Fin (TryLetterSize C) :=
  leftPC (q:=ScanArmSize C) (r:=TryTailSize C)
    (rightPC (q:=2) (r:=Wide.size C) ((Wide.codec C).symm (done true)))

def tryResultPC {C : ℕ} (f g : Bool) : Fin (TryLetterSize C) :=
  rightPC (q:=ScanArmSize C) (r:=TryTailSize C)
    (rightPC (q:=TryRestoreSize C) (r:=PairMatchSize C) (pairMatchReturnPC f g))

theorem alphabet_scan_prefix_framed {C inputN n m w : ℕ} (e : Fin CellWorkSize↪Fin C) (saved r s : Fin C)
    (hSaved : saved∉Set.range e) (hROut : r∉Set.range e) (hSOut : s∉Set.range e)
    (h : n≤2^w) (d : Fin n→Fin m→Fin n) (x : Fin inputN→Bool) (table : DensePrefix x w d) (p q U V : Fin n)
    (remaining : ℕ) (hRemain : remaining≤m) (i : Fin (inputN+2)) (hI : i.val≤n*(m*w)+1) (b : ℕ) (t : ℕ→Symbol)
    (ws : List (Row C))
    (hWpos : 0<w) (hZ : value (column (e 0) ws)=0) (hCnt : value (column (e 9) ws)=remaining)
    (hP : value (column saved ws)=p.val) (hW : value (column (e 11) ws)=w)
    (hOne : value (column (e 12) ws)=1) (hQ : value (column (e 13) ws)=q.val)
    (hStride : value (column (e 5) ws)=m*w)
    (hR : value (column r ws)=U.val) (hS : value (column s ws)=V.val)
    (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    ∃ (as : List (Fin 1)) (pc : Fin (TryLetterSize C)) (j : Fin (inputN+2))
      (u : ℕ→Symbol) (out : List (Row C)),
      as.length≤(remaining+1)*(scanStepDebit C ws.length n m w+1) ∧
      BoundedTrace (alphabetScan e saved r s) x (b+1+C*ws.length) (tryLetterStart i b t) as ∧
      FirstExit (alphabetScan e saved r s) x scanStop (tryLetterStart i b t) as (alignedAt pc j b u) ∧
      scanResult (alignedAt pc j b u)=seek (fun a => decide (pairStep d (p,q) a=(U,V))) remaining ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ (∀ k,k∉Set.range e → column k out=column k ws) ∧
      u b=marker ∧ u (b+1+C*ws.length)=marker ∧ j.val≤n*(m*w)+1 := by
  let N := n*(m*w)
  let test := fun a : Fin m => decide (pairStep d (p,q) a=(U,V))
  let M := tryLetter e saved r s
  have splitExit : tryLetterExit (C:=C)=(fun p => scanAgain p || scanStop p) := funext scan_exit_split
  induction remaining generalizing i t ws with
  | zero =>
    obtain ⟨as,u,out,hTime,hBound,hRun,hRows,hLen,hKeep,hLeft,hRight⟩ := try_letter_empty_framed e saved r s x i b t ws hZ hCnt hl hw hr
    rw [splitExit] at hRun
    have ⟨_,hStop,hResult⟩ := scan_empty_return (C:=C) i b u
    obtain ⟨hE,hS⟩ := looping_finish M scanAgain scanStop x hRun hBound hStop
    refine ⟨as,tryEmptyPC,i,u,out,?_,hS,hE,hResult,hRows,hLen,hKeep,hLeft,hRight,hI⟩
    have hCost : 4*(C*ws.length)+4≤scanStepDebit C ws.length n m w+1 := by
      unfold scanStepDebit
      dsimp only
      omega
    simpa only [Nat.zero_add,Nat.one_mul] using hTime.trans hCost
  | succ v ih =>
    let a : Fin m := ⟨v,by omega⟩
    let f := decide (d p a≠U)
    let g := decide (d q a≠V)
    obtain ⟨as,u,out,j,hTime,hBound,hRun,hRows,hLen,hCount,hKeep,hInside,hZero,hStride',hLeft,hRight,hJ⟩ :=
      try_letter_prefix_first e saved r s hSaved hROut hSOut h d x table p q U V a i b t ws hWpos
        hZ hCnt hP hW hOne hQ hStride hR hS hFit hCap hl hw hr
    obtain ⟨hAgain,hStop,hResult⟩ := scan_label_return f g j b u hRun.at_end
    rw [splitExit] at hRun
    have hGoal : Bool.not (f || g)=test a := by
      dsimp [f,g,test]
      by_cases hp : d p a=U <;> by_cases hq : d q a=V <;> simp [pairStep,hp,hq]
    have hB₁ : wideCellDebit C ws.length w ((p.val*m+a.val)*w) a.val p.val i.val≤
        wideCellDebit C ws.length w N m n (N+1) :=
      cell_debit_le (by have := transition_cell_end (w:=w) p a; omega) a.isLt.le
        hI p.isLt.le
    have hB₂ : wideCellDebit C ws.length w ((q.val*m+a.val)*w) a.val q.val ((p.val*m+a.val)*w+w+1)≤
        wideCellDebit C ws.length w N m n (N+1) :=
      cell_debit_le (by have := transition_cell_end (w:=w) q a; omega) a.isLt.le
        (by have := transition_cell_end (w:=w) p a; dsimp [N]; omega) q.isLt.le
    have hJi : j.val≤n*(m*w)+1 := by
      rw [hJ]
      exact Nat.add_le_add_right (transition_cell_end q a) 1
    have hT : as.length≤scanStepDebit C ws.length n m w := by
      dsimp only [N] at hB₁ hB₂
      unfold scanStepDebit
      dsimp only
      omega
    have hEq : seek test (v+1)=(test a || seek test v) := by
      rw [P11.FixedTyping.LabelledGraph.Stream.Config.seek,dif_pos a.isLt]
      change (if test a then true else seek test v)=(test a || seek test v)
      cases test a <;> rfl
    by_cases hTest : test a=true
    · have hStop' : atExit scanStop (tryLetterEnd f g j b u)=true := hStop.trans (hGoal.trans hTest)
      obtain ⟨hE,hS⟩ := looping_finish M scanAgain scanStop x hRun hBound hStop'
      refine ⟨as,tryResultPC f g,j,u,out,?_,hS,hE,?_,hRows,hLen,hKeep,hLeft,hRight,hJi⟩
      · exact hT.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega)))
      · change scanResult (tryLetterEnd f g j b u)=_
        rw [hResult,hGoal,hEq,hTest]
        rfl
    · have hTest' : test a=false := Bool.eq_false_of_not_eq_true hTest
      have hMiss : (f || g)=true := by
        have h := hGoal.trans hTest'
        cases hc : f || g <;> simp [hc] at h ⊢
      have hAgain' := hAgain.trans hMiss
      have hStop' := hStop.trans (hGoal.trans hTest')
      obtain ⟨bs,pc,k,tOut,rows,hBT,hBS,hBE,hOut,hRowsOut,hRowsLen,hKeepOut,hL,hR',hCursor⟩ := ih (by omega) j
        hJi u out
        ((congrArg value hZero).trans hZ) hCount
        ((congrArg value (hKeep saved hSaved)).trans hP)
        ((congrArg value (hInside 11 (by decide) (by decide) (by decide) (by decide))).trans hW)
        ((congrArg value (hInside 12 (by decide) (by decide) (by decide) (by decide))).trans hOne)
        ((congrArg value (hInside 13 (by decide) (by decide) (by decide) (by decide))).trans hQ)
        ((congrArg value hStride').trans hStride)
        ((congrArg value (hKeep r hROut)).trans hR)
        ((congrArg value (hKeep s hSOut)).trans hS)
        (hLen.symm ▸ hFit) (hLen.symm ▸ hCap) hLeft hRows (by rw [hLen]; exact hRight)
      rw [hLen] at hBT hBS hRowsLen hR'
      have hRestart := scan_restart e saved r s f g j b u
      obtain ⟨hE,hS⟩ := looping_iteration M scanAgain scanStop x (0 : Fin 1) hRun hBound
        hAgain' hStop' (hRestart.symm ▸ hBE) (hRestart.symm ▸ hBS)
      refine ⟨as++0::bs,pc,k,tOut,rows,?_,hS,hE,?_,hRowsOut,hRowsLen,?_,hL,hR',hCursor⟩
      · rw [List.length_append,List.length_cons,Nat.succ_mul]
        omega
      · rw [hEq,hTest']
        exact hOut
      · intro p hp
        exact (hKeepOut p hp).trans (hKeep p hp)

theorem alphabet_scan_physical_framed {C n m w : ℕ} (e : Fin CellWorkSize↪Fin C) (saved r s : Fin C)
    (hSaved : saved∉Set.range e) (hROut : r∉Set.range e) (hSOut : s∉Set.range e)
    (h : n≤2^w) (d : Fin n→Fin m→Fin n) (p q U V : Fin n)
    (remaining : ℕ) (hRemain : remaining≤m) (i : Fin (n*(m*w)+2)) (b : ℕ) (t : ℕ→Symbol)
    (ws : List (Row C))
    (hWpos : 0<w) (hZ : value (column (e 0) ws)=0) (hCnt : value (column (e 9) ws)=remaining)
    (hP : value (column saved ws)=p.val) (hW : value (column (e 11) ws)=w)
    (hOne : value (column (e 12) ws)=1) (hQ : value (column (e 13) ws)=q.val)
    (hStride : value (column (e 5) ws)=m*w)
    (hR : value (column r ws)=U.val) (hS : value (column s ws)=V.val)
    (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    ∃ (as : List (Fin 1)) (pc : Fin (TryLetterSize C)) (j : Fin (n*(m*w)+2))
      (u : ℕ→Symbol) (out : List (Row C)),
      as.length≤(remaining+1)*(scanStepDebit C ws.length n m w+1) ∧
      BoundedTrace (alphabetScan e saved r s) (raw h d) (b+1+C*ws.length) (tryLetterStart i b t) as ∧
      FirstExit (alphabetScan e saved r s) (raw h d) scanStop (tryLetterStart i b t) as (alignedAt pc j b u) ∧
      scanResult (alignedAt pc j b u)=seek (fun a => decide (pairStep d (p,q) a=(U,V))) remaining ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ (∀ k,k∉Set.range e → column k out=column k ws) ∧
      u b=marker ∧ u (b+1+C*ws.length)=marker := by
  obtain ⟨as,pc,j,u,out,hT,hS',hE,hR',hData,hLen,hKeep,hL,hEnd,_⟩ :=
    alphabet_scan_prefix_framed e saved r s hSaved hROut hSOut h d (raw h d) (raw_dense_prefix h d)
    p q U V remaining hRemain i (by have := i.isLt; omega) b t ws hWpos hZ hCnt hP hW hOne hQ
    hStride hR hS hFit hCap hl hw hr
  exact ⟨as,pc,j,u,out,hT,hS',hE,hR',hData,hLen,hKeep,hL,hEnd⟩

theorem alphabet_scan_physical_first {C n m w : ℕ} (e : Fin CellWorkSize↪Fin C) (saved r s : Fin C)
    (hSaved : saved∉Set.range e) (hROut : r∉Set.range e) (hSOut : s∉Set.range e)
    (h : n≤2^w) (d : Fin n→Fin m→Fin n) (p q U V : Fin n)
    (remaining : ℕ) (hRemain : remaining≤m) (i : Fin (n*(m*w)+2)) (b : ℕ) (t : ℕ→Symbol)
    (ws : List (Row C))
    (hWpos : 0<w) (hZ : value (column (e 0) ws)=0) (hCnt : value (column (e 9) ws)=remaining)
    (hP : value (column saved ws)=p.val) (hW : value (column (e 11) ws)=w)
    (hOne : value (column (e 12) ws)=1) (hQ : value (column (e 13) ws)=q.val)
    (hStride : value (column (e 5) ws)=m*w)
    (hR : value (column r ws)=U.val) (hS : value (column s ws)=V.val)
    (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    ∃ (as : List (Fin 1)) (z : Config (TryLetterSize C) (n*(m*w))),
      as.length≤(remaining+1)*(scanStepDebit C ws.length n m w+1) ∧
      BoundedTrace (alphabetScan e saved r s) (raw h d) (b+1+C*ws.length) (tryLetterStart i b t) as ∧
      FirstExit (alphabetScan e saved r s) (raw h d) scanStop (tryLetterStart i b t) as z ∧
      scanResult z=seek (fun a => decide (pairStep d (p,q) a=(U,V))) remaining := by
  obtain ⟨as,pc,j,u,_,hT,hS,hE,hAnswer,_,_,_,_,_⟩ :=
    alphabet_scan_physical_framed e saved r s hSaved hROut hSOut h d p q U V remaining hRemain i b t ws
      hWpos hZ hCnt hP hW hOne hQ hStride hR hS hFit hCap hl hw hr
  exact ⟨as,alignedAt pc j b u,hT,hS,hE,hAnswer⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
