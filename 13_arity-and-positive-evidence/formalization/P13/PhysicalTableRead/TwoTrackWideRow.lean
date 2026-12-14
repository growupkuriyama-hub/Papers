import P13.PhysicalTableRead.TwoTrackWideControl

/-! A row proof accounts for every individual visit. The only write
that changes the work tape is at the designated destination column. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (payload)

private def seen {C : ℕ} (w : Row C) (x : Fin C) (p : ℕ) : Bool :=
  if x.val<p then w x else false

private theorem seen_next {C : ℕ} (w : Row C) (x p : Fin C) :
    (if p=x then w p else seen w x p.val)=seen w x (p.val+1) := by
  by_cases h : p=x
  · subst p
    simp [seen]
  · have hn : p.val≠x.val := fun he => h (Fin.ext he)
    by_cases hp : x.val<p.val
    · simp [seen,h,hp,show x.val<p.val+1 by omega]
    · simp [seen,h,hp,show ¬ x.val<p.val+1 by omega]

private theorem gather_from {C c n : ℕ}
    (mode : Register.Mode) (src dst : Fin C) (initialFlag f : Bool) (a : Fin c)
    (input : Fin n → Bool) (i : Fin (n+2)) (k j : ℕ) (t : ℕ → Symbol)
    (w : Row C) (h : RowBits t j w) (hk : j+C≤k)
    (last : Fin C) (hn : last.val+1=C)
    (p : Fin C) (r : ℕ) (hp : p.val+r+1=C) :
    let cell := Register.cell mode f (w src) (w dst)
    Replay (program mode src dst initialFlag) input k a (r+1)
      (active (gather p f (seen w src p.val) (seen w dst p.val)) i (j+p.val) t)
      (active (place last cell.1 cell.2) i (j+last.val) t) := by
  let cell := Register.cell mode f (w src) (w dst)
  change Replay _ _ _ _ _ _ (active (place last cell.1 cell.2) i (j+last.val) t)
  have hs : j+p.val≤k := by have := p.isLt; omega
  induction r generalizing p with
  | zero =>
    have he : p=last := Fin.ext (by omega)
    subst p
    have hnot : ¬last.val+1<C := by omega
    have hsrc : seen w src (last.val+1)=w src := by simp [seen,hn,src.isLt]
    have hdst : seen w dst (last.val+1)=w dst := by simp [seen,hn,dst.isLt]
    have hact : action mode src dst (gather last f (seen w src last.val) (seen w dst last.val))
        (t (j+last.val))=some (place last cell.1 cell.2,t (j+last.val),.stay) := by
      simp only [h last,action,gather,payload,if_true,dif_neg hnot,seen_next,hsrc,hdst,cell]
    exact Replay.push hs (local_same mode src dst initialFlag input i a hact rfl) (Replay.stop hs)
  | succ r ih =>
    have hn' : p.val+1<C := by omega
    let pn : Fin C := ⟨p.val+1,hn'⟩
    have hact : action mode src dst (gather p f (seen w src p.val) (seen w dst p.val))
        (t (j+p.val))=some (gather pn f (seen w src pn.val) (seen w dst pn.val),
          t (j+p.val),.right) := by
      simp only [h p,action,gather,payload,if_true,dif_pos hn',pn,seen_next]
    have hm : moveNat .right (j+p.val)=some (j+pn.val) := by simp [moveNat,pn,Nat.add_assoc]
    exact Replay.push hs (local_same mode src dst initialFlag input i a hact hm)
      (ih pn (by dsimp [pn]; omega) (by dsimp [pn]; omega))

private theorem place_from {C c n : ℕ}
    (mode : Register.Mode) (src dst : Fin C) (initialFlag f b : Bool) (a : Fin c)
    (input : Fin n → Bool) (i : Fin (n+2)) (k j : ℕ) (t : ℕ → Symbol)
    (w : Row C) (h : RowBits t j w) (hk : j+C≤k)
    (p : Fin C) (r : ℕ) (hp : p.val=dst.val+r) :
    Replay (program mode src dst initialFlag) input k a (r+1)
      (active (place p f b) i (j+p.val) t)
      (active (advance dst f) i (j+dst.val) (put t (j+dst.val) (payload b))) := by
  induction r generalizing p with
  | zero =>
    have he : p=dst := Fin.ext hp
    subst p
    have hs : j+dst.val≤k := by have := dst.isLt; omega
    have hact : action mode src dst (place dst f b) (t (j+dst.val)) =
        some (advance dst f,payload b,.stay) := by simp [h dst,action,place,payload]
    exact Replay.push hs (local_step mode src dst initialFlag input i a hact rfl) (Replay.stop hs)
  | succ r ih =>
    have hp' : 0<p.val := by omega
    have hn : p≠dst := fun h => by
      have he := congrArg Fin.val h
      omega
    let pn : Fin C := ⟨p.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩
    have hs : j+p.val≤k := by have := p.isLt; omega
    have hact : action mode src dst (place p f b) (t (j+p.val))=
        some (place pn f b,t (j+p.val),.left) := by
      simp only [h p,action,place,payload,if_true,if_neg hn,if_pos hp',pn]
    have hm : moveNat .left (j+p.val)=some (j+pn.val) := by
      simp only [moveNat,if_neg (show j+p.val≠0 by omega),Option.some.injEq]
      dsimp [pn]; omega
    exact Replay.push hs (local_same mode src dst initialFlag input i a hact hm)
      (ih pn (by dsimp [pn]; omega))

private theorem advance_from {C c n : ℕ}
    (mode : Register.Mode) (src dst : Fin C) (initialFlag f : Bool) (a : Fin c)
    (input : Fin n → Bool) (i : Fin (n+2)) (k j : ℕ) (t : ℕ → Symbol)
    (w : Row C) (h : RowBits t j w) (hk : j+C≤k) (p : Fin C) (r : ℕ) (hp : p.val+r+1=C) :
    Replay (program mode src dst initialFlag) input k a (r+1)
      (active (advance p f) i (j+p.val) t)
      (active (ready src f) i (j+C) t) := by
  induction r generalizing p with
  | zero =>
    have hs : j+p.val≤k := by omega
    have hact : action mode src dst (advance p f) (t (j+p.val))=
        some (ready src f,t (j+p.val),.right) := by
      simp [h p,action,advance,payload,show ¬p.val+1<C by omega]
    have hm : moveNat .right (j+p.val)=some (j+C) := by
      simp only [moveNat,Option.some.injEq]; omega
    exact Replay.push hs (local_same mode src dst initialFlag input i a hact hm) (Replay.stop hk)
  | succ r ih =>
    have hn : p.val+1<C := by omega
    let pn : Fin C := ⟨p.val+1,hn⟩
    have hs : j+p.val≤k := by omega
    have hact : action mode src dst (advance p f) (t (j+p.val))=
        some (advance pn f,t (j+p.val),.right) := by
      simp [h p,action,advance,payload,hn,pn]
    have hm : moveNat .right (j+p.val)=some (j+pn.val) := by simp [moveNat,pn,Nat.add_assoc]
    exact Replay.push hs (local_same mode src dst initialFlag input i a hact hm)
      (ih pn (by dsimp [pn]; omega))

/-- A fixed finite head-motion table performs one row of the ALU in
at most 3C transitions (C columns). All intermediate positions are
bounded by the first cell of the following row. -/
theorem row_replay {C c n : ℕ}
    (mode : Register.Mode) (src dst : Fin C) (initialFlag f : Bool) (a : Fin c)
    (input : Fin n → Bool) (i : Fin (n+2)) (k j : ℕ) (t : ℕ → Symbol)
    (w : Row C) (h : RowBits t j w) (hk : j+C≤k) :
    let cell := Register.cell mode f (w src) (w dst)
    ∃ fuel, fuel≤3*C ∧
      Replay (program mode src dst initialFlag) input k a fuel
        (active (ready src f) i j t)
        (active (ready src cell.1) i (j+C) (put t (j+dst.val) (payload cell.2))) := by
  let cell := Register.cell mode f (w src) (w dst)
  have hp := src.isLt
  have hd := dst.isLt
  let last : Fin C := ⟨C-1,by omega⟩
  have hg := gather_from mode src dst initialFlag f a input i k j t w h hk last
    (by dsimp [last]; omega) (first src) (C-1) (by dsimp [first]; omega)
  have hg' : Replay (program mode src dst initialFlag) input k a C (active (ready src f) i j t)
      (active (place last cell.1 cell.2) i (j+last.val) t) := by
    simpa only [first,seen,Nat.not_lt_zero,if_false,ready,Nat.add_zero,show C-1+1=C by omega]
      using hg
  let r := C-1-dst.val
  have hw := place_from mode src dst initialFlag cell.1 cell.2 a input i k j t w h hk last r
    (by dsimp [last,r]; omega)
  have ht := advance_from mode src dst initialFlag cell.1 a input i k j
    (put t (j+dst.val) (payload cell.2)) (writeCol dst cell.2 w) (h.write dst cell.2) hk dst r
    (by dsimp [r]; omega)
  exact ⟨C+(r+1)+(r+1),by dsimp [r]; omega,(hg'.join hw).join ht⟩

end P11.Complexity.WorkTape.TwoTrack.Wide
