import P13.PhysicalBoundedQueries
import P13.PhysicalTableRead.TwoTrackComputedQuery

/-! A physical transition-table bit query, with both address products
computed on the binary tape. The caller supplies state, letter,
bit index plus one, and the two fixed strides, not a precomputed
address. The two scratch loops never retain the table. -/
namespace P13.Diagnostics.Indexed.TransitionTape

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

abbrev RawBank := Row 8
abbrev rawPC := 3*Wide.size 8+(3*Wide.size 8+(Wide.size 8+(2+(2+(Wide.size 8+4)))))

def innerProduct : Driver 8 3 1 := multiplyAdd 0 1 2 3

def outerQuery : Source (3*Wide.size 8+(Wide.size 8+(2+(2+(Wide.size 8+4))))) 1 :=
  computedQuery 0 4 5 3 6

def rawQuery : Source rawPC 1 :=
  link (drive innerProduct) outerQuery (nodeExit multiplyDone) (fun _ => outerQuery.initial)

def rawQueryStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) : Config rawPC n :=
  mapConfig leftPC (driveStart innerProduct 0 i (b+1) t)

def rawQueryReturn {n : ℕ} (x : InputSymbol) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    Config rawPC n :=
  mapConfig rightPC (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC
    (mapConfig rightPC (observed (C:=8) x i b t)))))

def cellMatrix {n m w : ℕ} (d : Fin n→Fin m→Fin n) : Fin n→Fin (m*w)→Bool :=
  fun p o =>
    let (a,j) := (finProdFinEquiv (m:=m) (n:=w)).symm o
    (d p a).val.testBit j.val

theorem raw_eq_flat {n m w : ℕ} (h : n≤2^w) (d : Fin n→Fin m→Fin n) :
    raw h d=flatMatrix (cellMatrix (w:=w) d) := rfl

theorem compiled_transition_bit {n m w : ℕ} (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (p : Fin n) (a : Fin m) (j : Fin w) (i : Fin (n*(m*w)+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List RawBank)
    (hZ : value (column 0 ws)=0)
    (hA : value (column 1 ws)=a.val) (hW : value (column 2 ws)=w)
    (hJ : value (column 3 ws)=j.val+1)
    (hP : value (column 4 ws)=p.val) (hStride : value (column 5 ws)=m*w)
    (hCap : n*(m*w)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+8*ws.length)=marker) :
    let dest := inputIndex (address p a j)
    let C := 4*(8*ws.length)+3
    ∃ (xs : List (Fin 1)) (u : ℕ→Symbol) (vs : List RawBank),
      xs.length≤4*((2*a.val+1)*C+1+((2*p.val+1)*C+1+4*(8*ws.length)+i.val+7+(dest.val+1)*C)) ∧
      Within (compile rawQuery) (raw h d) (2*(b+1+8*ws.length)+1)
        (encode (rawQueryStart i b t)) xs ∧
      read (unboundedStep (compile rawQuery) (raw h d)) (encode (rawQueryStart i b t)) xs =
        encode (rawQueryReturn (.bit ((d p a).val.testBit j.val)) dest b u) ∧
      Rows u (b+1) vs ∧ vs.length=ws.length ∧
      value (column 3 vs)=dest.val ∧
      (∀ p : Fin 8, p≠1 → p≠3 → p≠4 → p≠6 → column p vs=column p ws) ∧
      (∀ x,x≤b ∨ b+8*ws.length<x → u x=t x) := by
  let input := raw h d
  let col := finProdFinEquiv (a,j)
  let dest := inputIndex (address p a j)
  have hc : col.val+1= j.val+1+a.val*w := by
    change j.val+w*a.val+1=_
    ring
  have hInner : value (column 3 ws)+value (column 1 ws)*value (column 2 ws)=col.val+1 := by
    rw [hJ,hA,hW,hc]
  have hn : 1≤n := Nat.succ_le_iff.mpr (Nat.zero_lt_of_lt p.isLt)
  have hCols : m*w ≤ n*(m*w) := by simpa using Nat.mul_le_mul_right (m*w) hn
  have hFit : value (column 3 ws)+value (column 1 ws)*value (column 2 ws)<2^ws.length :=
    hInner ▸ ((Nat.succ_le_of_lt col.isLt).trans hCols).trans_lt hCap
  obtain ⟨middle,hExec,hVal,hOld⟩ := multiplyAdd_until (0 : Fin 8) 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    input i ws _ rfl hZ hFit
  obtain ⟨xs,v,ht,hS,hE,hRows,hBound⟩ := hExec.replay b t hl hw hr
  rw [List.length_replicate,hA] at ht
  change xs.length≤(2*a.val+1)*(4*(8*ws.length)+3) at ht
  change (∀ x,x≤b ∨ b+8*ws.length<x → v x=t x) at hBound
  have hLen : middle.length=ws.length := hExec.live.width
  have hl' := (hBound b (.inl le_rfl)).trans hl
  have hr' : v (b+1+8*middle.length)=marker := by rw [hLen,hBound _ (.inr (by omega)),hr]
  have h0' : value (column 0 middle)=0 := by rw [hOld 0 (by decide) (by decide),hZ]
  have h4' : value (column 4 middle)=p.val := by rw [hOld 4 (by decide) (by decide),hP]
  have h5' : value (column 5 middle)=m*w := by rw [hOld 5 (by decide) (by decide),hStride]
  have hd : matrixAddress p col=dest.val := rfl
  have hBit : cellMatrix d p col=(d p a).val.testBit j.val := by
    simp [cellMatrix,col]
  obtain ⟨ys,u,vs,hT,hS',hR,hRows',hLen',hAcc,hSaved,hFrame⟩ :=
    computed_query_replay (0 : Fin 8) 4 5 3 6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (cellMatrix d) p col i b v middle h0' h4' h5' (hVal.trans hInner)
      (by simpa only [hLen] using hCap) hl' hRows hr'
  rw [hLen,hd] at hT
  rw [hLen] at hS' hLen'
  rw [hBit] at hR
  have hRet : matrixPosition p col=dest := rfl
  rw [hRet] at hR
  rw [←raw_eq_flat h d] at hS' hR
  let resume := fun (_ : Fin (3*Wide.size 8)) => outerQuery.initial
  have hStart : resumeConfig resume (driveStart innerProduct 2 i (b+1) v) =
      mapConfig leftPC (driveStart (multiplyAdd (0 : Fin 8) 4 5 3) 0 i (b+1) v) := rfl
  change FirstExit (drive innerProduct) input (nodeExit multiplyDone) (driveStart innerProduct 0 i (b+1) t)
    xs (driveStart innerProduct 2 i (b+1) v) at hE
  obtain ⟨hTrace,hRun⟩ := hE.chain_bounded (drive innerProduct) outerQuery
    (nodeExit multiplyDone) resume input (0 : Fin 1) hS (hStart.symm ▸ hS')
  change read (TwoTrack.step outerQuery input) _ ys = _ at hR
  rw [hStart,hR] at hRun
  refine ⟨expand (xs++0::ys),u,vs,?_,hTrace.expand,?_,hRows',hLen',?_,?_,?_⟩
  · rw [TwoTrack.Counter.expand_length,List.length_append,List.length_cons]
    apply Nat.mul_le_mul_left
    calc
      xs.length+(ys.length+1) = (xs.length+1)+ys.length := by omega
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add_right ht 1) hT
  · rw [read_expand]
    exact congrArg encode hRun
  · rw [hAcc (by decide),hd]
  · intro u hu ha hp hs
    exact (hSaved u hp ha hs).trans (hOld u hu ha)
  · intro k hk
    exact (hFrame k (by simpa only [hLen] using hk)).trans (hBound k hk)

end P13.Diagnostics.Indexed.TransitionTape
