import P13.PhysicalCounting.DiagnosticFencedPadding

/-! Scan the original portion of the bank and mark one as-yet
unprocessed row. A blank fence ends the scan before any later padding.
Only column one of the selected row can be written. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (payload)

def markSite (C p : ℕ) (hp : p<4+(C+1)) : Fin (4+(C+1)) := ⟨p,hp⟩

def markCountdown (C r : ℕ) (hr : r≤C) : Fin (4+(C+1)) := markSite C (4+r) (by omega)

def rowMarkProgram (C : ℕ) : Source (4+(C+1)) 1 where
  initial := 0
  action p _ v _ :=
    if p.val=0 then
      if v=blank then .next 3 v .stay .stay
      else if v.1 then .next 1 v .stay .right
      else .reject
    else if p.val=1 then
      if !v.1 then .reject
      else if v.2 then .next (markCountdown C (C-1) (Nat.sub_le _ _)) v .stay .stay
      else .next 2 (payload true) .stay .stay
    else if p.val=4 then .next 0 v .stay .stay
    else if 4<p.val then .next ⟨p.val-1,by have := p.isLt; omega⟩ v .stay .right
    else .next p v .stay .stay

def rowMarkExit {C : ℕ} (p : Fin (4+(C+1))) : Bool := p.val=2 || p.val=3

private theorem scan_entry_payload {C n : ℕ} (x : Fin n→Bool) (i : Fin (n+2))
    (j : ℕ) (t : ℕ→Symbol) (b : Bool) (h : t j=payload b) :
    TwoTrack.step (rowMarkProgram C) x (bankAt 0 i j t) 0=bankAt 1 i (j+1) t := by
  have ht : put t j (payload b)=t := by rw [←h]; exact Counter.put_same _ _
  cases b <;> simp [TwoTrack.step,rowMarkProgram,bankAt,move,moveNat,h,payload,blank] <;> exact ht

private theorem scan_mark_unseen {C n : ℕ} (x : Fin n→Bool) (i : Fin (n+2))
    (j : ℕ) (t : ℕ→Symbol) (h : t j=payload false) :
    TwoTrack.step (rowMarkProgram C) x (bankAt 1 i j t) 0=
      bankAt 2 i j (put t j (payload true)) := by
  simp [TwoTrack.step,rowMarkProgram,bankAt,move,moveNat,h,payload,
    Nat.mod_eq_of_lt (by omega : 1<4+(C+1)),show 4+(C+1)≠1 by omega]

private theorem scan_skip_seen {C n : ℕ} (x : Fin n→Bool) (i : Fin (n+2))
    (j : ℕ) (t : ℕ→Symbol) (h : t j=payload true) :
    TwoTrack.step (rowMarkProgram C) x (bankAt 1 i j t) 0=
      bankAt (markCountdown C (C-1) (Nat.sub_le _ _)) i j t := by
  have ht : put t j (payload true)=t := by rw [←h]; exact Counter.put_same _ _
  simp [TwoTrack.step,rowMarkProgram,bankAt,move,moveNat,h,payload,
    Nat.mod_eq_of_lt (by omega : 1<4+(C+1)),show 4+(C+1)≠1 by omega]
  exact ht

private theorem scan_stop_fence {C n : ℕ} (x : Fin n→Bool) (i : Fin (n+2))
    (j : ℕ) (t : ℕ→Symbol) (h : t j=blank) :
    TwoTrack.step (rowMarkProgram C) x (bankAt 0 i j t) 0=bankAt 3 i j t := by
  simp [TwoTrack.step,rowMarkProgram,bankAt,move,moveNat,h,
    show put t j blank=t by rw [←h]; exact Counter.put_same _ _]

private theorem skip_row_until {C n : ℕ} (x : Fin n→Bool) (i : Fin (n+2))
    (j r : ℕ) (hr : r≤C) (t : ℕ→Symbol) :
    let M := rowMarkProgram C
    let v := List.replicate (r+1) (0 : Fin 1)
    BeforeExit M x (rowMarkExit (C:=C)) (bankAt (markCountdown C r hr) i j t) v
      (bankAt 0 i (j+r) t) ∧ BoundedTrace M x (j+r) (bankAt (markCountdown C r hr) i j t) v := by
  induction r generalizing j with
  | zero =>
    have hStep : TwoTrack.step (rowMarkProgram C) x (bankAt (markCountdown C 0 hr) i j t) 0=
        bankAt 0 i j t := by
      simp [TwoTrack.step,rowMarkProgram,bankAt,markCountdown,markSite,move,moveNat,Counter.put_same]
    change BeforeExit _ _ _ _ [0] _ ∧ BoundedTrace _ _ _ _ [0]
    refine ⟨.cons rfl ?_,.cons le_rfl ?_⟩ <;> rw [hStep]
    · exact .nil _
    · exact .nil le_rfl
  | succ r ih =>
    have hStep : TwoTrack.step (rowMarkProgram C) x (bankAt (markCountdown C (r+1) hr) i j t) 0=
        bankAt (markCountdown C r (by omega)) i (j+1) t := by
      have e : 4+(r+1)-1=4+r := by omega
      simp [TwoTrack.step,rowMarkProgram,bankAt,markCountdown,markSite,e,
        show 4+(r+1)≠0 by omega,show 4+(r+1)≠1 by omega,show 4+(r+1)≠4 by omega,
        show 4<4+(r+1) by omega,move,moveNat,Counter.put_same]
    have hCtrl : atExit (rowMarkExit (C:=C)) (bankAt (markCountdown C (r+1) hr) i j t)=false := by
      simp [atExit,bankAt,markCountdown,markSite,rowMarkExit,
        show 4+(r+1)≠2 by omega,show 4+(r+1)≠3 by omega]
    obtain ⟨hE,hB⟩ := ih (j+1) (by omega)
    rw [show j+1+r=j+(r+1) by omega] at hE hB
    rw [List.replicate_succ]
    refine ⟨.cons hCtrl ?_,.cons (by change j≤j+(r+1); omega) ?_⟩ <;> rw [hStep]
    · exact hE
    · exact hB

private theorem before_first {q c n : ℕ} {M : Source q c} {x : Fin n→Bool} {exit : Fin q→Bool}
    {a b z : Config q n} {u v : List (Fin c)}
    (h : BeforeExit M x exit a u b) (j : FirstExit M x exit b v z) :
    FirstExit M x exit a (u++v) z := by
  induction h with
  | nil => exact j
  | cons hn _ ih => exact .more hn (ih j)

def firstUntagged {C : ℕ} (tag : Fin C) : List (Row C)→Option ℕ
  | [] => none
  | w::ws => if w tag then (firstUntagged tag ws).map Nat.succ else some 0

def markResult {C n : ℕ} (i : Fin (n+2)) (j fence : ℕ)
    (t : ℕ→Symbol) : Option ℕ→Config (4+(C+1)) n
  | none => bankAt 3 i fence t
  | some r =>
    let p := j+C*r+1
    bankAt 2 i p (put t p (payload true))

theorem scan_original_first {C n : ℕ} (hC : 1<C) (x : Fin n→Bool) (i : Fin (n+2))
    (j : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (hRows : Rows t j ws)
    (hFence : t (j+C*ws.length)=blank) :
    let M := rowMarkProgram C
    let fence := j+C*ws.length
    let tag : Fin C := ⟨1,hC⟩
    ∃ as : List (Fin 1), as.length≤(C+2)*ws.length+1 ∧
      FirstExit M x rowMarkExit (bankAt 0 i j t) as
        (markResult i j fence t (firstUntagged tag ws)) ∧
      BoundedTrace M x fence (bankAt 0 i j t) as := by
  induction hRows with
  | nil j =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at hFence ⊢
    have h := scan_stop_fence (C:=C) x i j t hFence
    refine ⟨[0],by simp,.more rfl ?_,.cons le_rfl ?_⟩ <;> rw [h]
    · exact .done (by
        simp [atExit,rowMarkExit,bankAt]
        exact Or.inr (Nat.mod_eq_of_lt (by omega : 3<4+(C+1))))
    · exact .nil le_rfl
  | @cons j w ws hw hWs ih =>
    let tag : Fin C := ⟨1,hC⟩
    let z : Fin C := ⟨0,by omega⟩
    let M := rowMarkProgram C
    let f := j+C*(w::ws).length
    have he : j+C+C*ws.length=f := by simp [f,List.length_cons,Nat.mul_succ]; omega
    have hi : j+1≤f := by
      dsimp [f]
      rw [Nat.mul_succ]
      omega
    have hStart : TwoTrack.step M x (bankAt 0 i j t) 0=bankAt 1 i (j+1) t := by
      apply scan_entry_payload
      simpa only [z,Nat.add_zero] using hw z
    cases hTag : w tag with
    | false =>
      have hMark := scan_mark_unseen (C:=C) x i (j+1) t (by simpa only [tag,hTag] using hw tag)
      have hRes : markResult (C:=C) i j f t (firstUntagged tag (w::ws))=
          bankAt 2 i (j+1) (put t (j+1) (payload true)) := by
        simp [markResult,firstUntagged,hTag]
      change ∃ as, as.length≤(C+2)*(w::ws).length+1 ∧ FirstExit M x rowMarkExit _ as
        (markResult i j f t (firstUntagged tag (w::ws))) ∧ BoundedTrace M x f _ as
      rw [hRes]
      refine ⟨[0,0],?_,.more rfl ?_,.cons (by change j≤f; omega) ?_⟩
      · change 2≤(C+2)*(ws.length+1)+1
        rw [Nat.mul_succ]
        omega
      · rw [hStart]
        apply FirstExit.more (by simp [atExit,rowMarkExit,bankAt,Nat.mod_eq_of_lt (by omega : 1<4+(C+1))])
        rw [hMark]
        exact .done (by
          simp [atExit,rowMarkExit,bankAt]
          exact Or.inl (Nat.mod_eq_of_lt (by omega : 2<4+(C+1))))
      · rw [hStart]
        apply BoundedTrace.cons hi
        rw [hMark]
        exact .nil hi
    | true =>
      have hSeen := scan_skip_seen (C:=C) x i (j+1) t (by simpa only [tag,hTag] using hw tag)
      have hNext : j+1+(C-1)=j+C := by omega
      obtain ⟨hSkip,hSB⟩ := skip_row_until x i (j+1) (C-1) (Nat.sub_le _ _) t
      rw [hNext] at hSkip hSB
      have hStartSkip : BeforeExit M x rowMarkExit (bankAt 0 i j t)
          (0::0::List.replicate (C-1+1) 0) (bankAt 0 i (j+C) t) := by
        apply BeforeExit.cons rfl
        rw [hStart]
        apply BeforeExit.cons (by simp [atExit,rowMarkExit,bankAt,Nat.mod_eq_of_lt (by omega : 1<4+(C+1))])
        rw [hSeen]
        exact hSkip
      have hf : j+C≤f := by omega
      have hStartB : BoundedTrace M x f (bankAt 0 i j t) (0::0::List.replicate (C-1+1) 0) := by
        apply BoundedTrace.cons (by change j≤f; omega)
        rw [hStart]
        apply BoundedTrace.cons hi
        rw [hSeen]
        exact hSB.mono hf
      obtain ⟨as,hT,hE,hB⟩ := ih (by rwa [he])
      rw [he] at hE hB
      change ∃ bs, bs.length≤(C+2)*(w::ws).length+1 ∧ FirstExit M x rowMarkExit _ bs
        (markResult i j f t (firstUntagged tag (w::ws))) ∧ BoundedTrace M x f _ bs
      have hRes : markResult (C:=C) i (j+C) f t (firstUntagged tag ws)=
          markResult i j f t (firstUntagged tag (w::ws)) := by
        cases h : firstUntagged tag ws with
        | none => simp [firstUntagged,hTag,h,markResult]
        | some r =>
          have hA : j+C+C*r+1=j+C*(r+1)+1 := by rw [Nat.mul_succ]; omega
          simp [firstUntagged,hTag,h,markResult,hA,Nat.succ_eq_add_one]
      refine ⟨(0::0::List.replicate (C-1+1) 0)++as,?_,hRes ▸ before_first hStartSkip hE,?_⟩
      · simp only [List.length_append,List.length_cons,List.length_replicate,Nat.mul_succ]
        omega
      · exact hStartB.append (hStartSkip.replay.symm ▸ hB)

end P13.Diagnostics.Indexed.PhysicalAdapter
