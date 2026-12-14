import P13.PhysicalCounting.OracleWalkReports

/-! The selection site's exact physical report. A true flag yields
a genuine bounded vertex stored on the tape; false cannot re-enter
the controller. The choice word is not part of the bank invariant. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

def selectReturnPC {C : ℕ} (sz dst tmp : Fin C) (ok : Bool) : Fin (Guess.selectSize C) :=
  rightPC (q:=C+2) (r:=2+Guess.rangeSize C)
    (rightPC (q:=2) (r:=Guess.rangeSize C) (drivePC (C:=C) (Wide.vertexResult ok)
      (((Wide.vertexDriver sz dst tmp).cmd (Wide.vertexResult ok)).macro (c:=1)).initial))

theorem select_return_aligned {C n : ℕ} (sz dst tmp : Fin C) (ok : Bool) (b : ℕ) (u : ℕ→Symbol) :
    Guess.selectReturn sz dst tmp ok (0 : Fin (n+2)) b u=alignedAt (selectReturnPC sz dst tmp ok) 0 (b+1) u := rfl

theorem select_return_label {C n : ℕ} (sz dst tmp : Fin C) (ok : Bool) (b : ℕ) (u : ℕ→Symbol)
    (hE : atExit (selectBlock sz dst tmp).exit (Guess.selectReturn sz dst tmp ok (0 : Fin (n+2)) b u)=true) :
    (selectBlock sz dst tmp).returned (selectReturnPC sz dst tmp ok)=some (flagLabel ok) := by
  have hf := Guess.flag_at_return sz dst tmp ok (0 : Fin (n+2)) b u
  rw [select_return_aligned] at hE hf
  change Guess.selectFlag (selectReturnPC sz dst tmp ok)=ok at hf
  change (if Guess.selectExit (selectReturnPC sz dst tmp ok) then
    some (flagLabel (Guess.selectFlag (selectReturnPC sz dst tmp ok))) else none).isSome=true at hE
  have h : Guess.selectExit (selectReturnPC sz dst tmp ok)=true := by
    cases he : Guess.selectExit (selectReturnPC sz dst tmp ok) <;> simp [he] at hE ⊢
  simp [selectBlock,h,hf]

theorem selection_report_sound {C n k : ℕ} (sz dst tmp : Fin C) (x : Fin n→Bool) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (hsz : sz≠tmp) (hsg : sz≠dst) (hgt : dst≠tmp)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker)
    {v : Config (Guess.selectSize C) n} {w : List (Fin 2)}
    (hE : FirstExit (selectBlock sz dst tmp).source x (selectBlock sz dst tmp).exit
      (blockAt (selectBlock sz dst tmp).source b t) w v)
    (hB : BoundedTrace (selectBlock sz dst tmp).source x k (blockAt (selectBlock sz dst tmp).source b t) w) :
    (∃ u, v=Guess.selectReturn sz dst tmp false 0 b u ∧
      (selectBlock sz dst tmp).returned (selectReturnPC sz dst tmp false)=some 0) ∨
    ∃ (a : Fin (value (column sz ws))) (u : ℕ→Symbol) (zs : List (Row C)),
      v=Guess.selectReturn sz dst tmp true 0 b u ∧
      (selectBlock sz dst tmp).returned (selectReturnPC sz dst tmp true)=some 1 ∧
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ value (column dst zs)=a.val ∧
      (∀ j,j≠dst → j≠tmp → column j zs=column j ws) ∧
      (∀ p,p≤b ∨ b+C*ws.length<p → u p=t p) := by
  have hEq : (selectBlock sz dst tmp).exit=Guess.selectExit (C:=C) := by
    funext p
    unfold Block.exit selectBlock
    by_cases h : Guess.selectExit p <;> simp [h]
  rw [hEq] at hE
  obtain ⟨a,u,hv,hRows,hFrame⟩ := Guess.select_exact_return sz dst tmp hsz x 0 b t ws
    hl hw hr hE hB
  let vs := Guess.fill dst a 0 ws
  let zs := vertexRows sz dst tmp vs
  have hWidth : zs.length=ws.length := by simp only [zs,vertexRows_length,vs,Guess.fill_length]
  have hSize : value (column sz vs)=value (column sz ws) :=
    congrArg value (Guess.preserves_column dst sz hsg a 0 ws)
  have hValue : value (column dst zs)=value (column dst vs) :=
    congrArg value (vertexRows_other sz dst tmp dst hgt vs)
  change v=Guess.selectReturn sz dst tmp (decide (value (column dst vs)<value (column sz vs))) 0 b u at hv
  have hTag : atExit (selectBlock sz dst tmp).exit v=true := by rw [hEq]; exact hE.at_end
  by_cases ha : value (column dst vs)<value (column sz vs)
  · have ht : value (column dst vs)<value (column sz ws) := by rwa [hSize] at ha
    simp only [ha,decide_true] at hv
    rw [hv] at hTag
    refine .inr ⟨⟨value (column dst vs),ht⟩,u,zs,hv,select_return_label sz dst tmp true b u hTag,
      hRows,hWidth,hValue,?_,hFrame⟩
    intro j hj hg
    exact (vertexRows_other sz dst tmp j hg vs).trans (Guess.preserves_column dst j hj a 0 ws)
  · simp only [ha,decide_false] at hv
    rw [hv] at hTag
    exact .inl ⟨u,hv,select_return_label sz dst tmp false b u hTag⟩

theorem selection_report_complete {C n cap : ℕ} (sz dst tmp : Fin C) (x : Fin n→Bool) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (hsz : sz≠tmp) (hsg : sz≠dst) (hgt : dst≠tmp)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker)
    (hCap : b+1+C*ws.length≤cap) (a : Fin (value (column sz ws))) :
    ∃ u zs, Block.Report (selectBlock sz dst tmp) x cap b t 1 (b+1) u (10*(C*ws.length)+12) ∧
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ value (column dst zs)=a.val ∧
      (∀ j,j≠dst → j≠tmp → column j zs=column j ws) ∧
      (∀ p,p≤b ∨ b+C*ws.length<p → u p=t p) := by
  have hEq : (selectBlock sz dst tmp).exit=Guess.selectExit (C:=C) := by
    funext p
    unfold Block.exit selectBlock
    by_cases h : Guess.selectExit p <;> simp [h]
  obtain ⟨u,w,hT,hE,hB,hRows,hValue,hKeep,hFrame⟩ :=
    Guess.select_any_vertex sz dst tmp hsz hsg hgt x 0 b t ws hl hw hr a
  rw [←hEq] at hE
  exact ⟨u,_,⟨selectReturnPC sz dst tmp true,w,hE,hB.mono hCap,
    select_return_label sz dst tmp true b u hE.at_end,by omega⟩,
    hRows,by rw [vertexRows_length,Guess.fill_length],hValue,hKeep,hFrame⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
