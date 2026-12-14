import P13.PhysicalDispatchTick

/-! Exact physical dispatch followed by a prepared source step:
live instructions run the checked bank program, terminal instructions
return the tagged accepting/rejecting ordinal without writes. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

theorem compiled_dispatched_next {q c n k : ℕ} (M : Program q c) (input : Fin n→Bool)
    (physicalInput : Fin (n+2)) (choice : Fin c)
    (s s' : Fin q) (I : Fin (n+2)) (J : Fin (k+1)) (word : Fin (2^(k+1)))
    (v : Bool) (di dj : Direction)
    (hInstruction : M.action s (readInput input I) (word.val.testBit J.val) choice=.next s' v di dj)
    (b : ℕ) (t : ℕ→Symbol) (data : List (Row 8)) (heads : List (Row 6))
    (hZ : value (column 0 data)=0) (hI : value (column 1 data)=J.val)
    (hM : value (column 2 data)=1) (hQ : value (column 5 data)=0) (hOne : value (column 6 data)=1)
    (hCopy : column 3 data=column 7 data) (hWord : value (column 7 data)=word.val) (hW : k+1≤data.length)
    (hOneH : value (column 0 heads)=1) (hi : value (column 1 heads)=I.val)
    (hNi : value (column 2 heads)=n+2) (hj : value (column 3 heads)=J.val) (hNj : value (column 4 heads)=k+1)
    (hLeft : t b=marker) (hData : Rows t (b+1) data)
    (hMid : t (b+1+8*data.length)=marker) (hHeads : Rows t (b+1+8*data.length+1) heads)
    (hRight : t (b+1+8*data.length+1+6*heads.length)=marker) :
    let b₂ := b+1+8*data.length
    let B := b₂+1+6*heads.length
    let timeW := (2*J.val+1)*(4*(8*data.length)+3)+1+
      (4*(word.val/2^J.val)+2)*(4*(8*data.length)+3)+12+1+(4*(8*data.length)+3)
    let obs := readInput input I
    let bit := word.val.testBit J.val
    let P := compile (dispatchTick M)
    let start := encode (mapConfig leftPC (actionEntry s obs bit physicalInput (b+1) t))
    ∃ (as : List (Fin c)) (u : ℕ→Symbol) (outData : List (Row 8)) (outHeads : List (Row 6)),
      as.length≤4*(2+(timeW+1+(8*data.length+1)+1+(6*(4*(6*heads.length)+3)+1))) ∧
      Within P input (2*B+1) start as ∧
      read (unboundedStep P input) start as=
        encode (mapConfig rightPC (mapConfig (framePC (actionTag (.next s' v di dj)))
          (checkedOutcome di dj physicalInput b₂ u I J))) ∧
      Rows u (b+1) outData ∧ outData.length=data.length ∧
      Rows u (b₂+1) outHeads ∧ outHeads.length=heads.length ∧
      value (column 7 outData)=(packedWrite word J v).val ∧
      (∀ I',move di I=some I' → value (column 1 outHeads)=I'.val) ∧
      (match move di I with
      | none => column 3 outHeads=column 3 heads
      | some _ => ∀ J',move dj J=some J' → value (column 3 outHeads)=J'.val) ∧
      packedOrdinalStep M input (activeRank s I J word) choice=
        nextRank s' v di dj I J word := by
  obtain ⟨sw,u,outData,outHeads,hTime,hTrace,hExit,hDR,hDL,hHR,hHL,hBit,hMoveI,hMoveJ,hRank⟩ :=
    checked_active_tick_first M input physicalInput choice s s' I J word v di dj hInstruction b t data heads
      hZ hI hM hQ hOne hCopy hWord hW hOneH hi hNi hj hNj hLeft hData hMid hHeads hRight
  let B := b+1+8*data.length+1+6*heads.length
  have hCap : b+1≤B := by dsimp [B]; omega
  have hT : BoundedTrace (selectedBody (M.action s (readInput input I) (word.val.testBit J.val) choice))
      input B (checkedEntry physicalInput b t) sw := by
    rw [hInstruction]
    exact hTrace
  have hE : FirstExit (selectedBody (M.action s (readInput input I) (word.val.testBit J.val) choice))
      input (selectedExit (M.action s (readInput input I) (word.val.testBit J.val) choice))
      (checkedEntry physicalInput b t) sw (checkedOutcome di dj physicalInput (b+1+8*data.length) u I J) := by
    rw [hInstruction]
    exact hExit
  obtain ⟨hLen,hWithin,hRead⟩ := compiled_dispatch_tick_body M input choice s (readInput input I)
    (word.val.testBit J.val) physicalInput b t hCap hT hE
  rw [hInstruction] at hRead
  refine ⟨_,u,outData,outHeads,?_,hWithin,hRead,hDR,hDL,hHR,hHL,hBit,hMoveI,?_,hRank⟩
  · rw [hLen]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hTime 2)
  · cases hh : move di I <;> simpa only [hh] using hMoveJ

def terminalRank {q n k : ℕ} (inst : Instruction q) : Fin (size q n k) :=
  match inst with
  | .accept => acceptingRank q n k
  | .reject => rejectingRank q n k
  | .next .. => rejectingRank q n k

theorem compiled_dispatched_terminal {q c n k : ℕ} (M : Program q c) (input : Fin n→Bool)
    (P : Fin (n+2)) (choice : Fin c) (s : Fin q) (I : Fin (n+2)) (J : Fin (k+1))
    (word : Fin (2^(k+1))) (b : ℕ) (t : ℕ→Symbol)
    (h : M.action s (readInput input I) (word.val.testBit J.val) choice=.accept ∨
         M.action s (readInput input I) (word.val.testBit J.val) choice=.reject) :
    let obs := readInput input I
    let bit := word.val.testBit J.val
    let inst := M.action s obs bit choice
    let D := compile (dispatchTick M)
    let start := encode (mapConfig leftPC (actionEntry s obs bit P (b+1) t))
    let as := expand [choice,choice]
    Within D input (2*(b+1)+1) start as ∧
      read (unboundedStep D input) start as=
        encode (mapConfig rightPC (mapConfig (framePC (actionTag inst)) (checkedEntry P b t))) ∧
      packedOrdinalStep M input (activeRank s I J word) choice=terminalRank inst := by
  let inst := M.action s (readInput input I) (word.val.testBit J.val) choice
  have hT : BoundedTrace (selectedBody inst) input (b+1) (checkedEntry P b t) [] := .nil le_rfl
  have hE : FirstExit (selectedBody inst) input (selectedExit inst)
      (checkedEntry P b t) [] (checkedEntry P b t) := by
    apply FirstExit.done
    rcases h with hA|hR
    · change inst=.accept at hA
      rw [hA]
      rfl
    · change inst=.reject at hR
      rw [hR]
      rfl
  obtain ⟨_,hS,hRead⟩ := compiled_dispatch_tick_body M input choice s (readInput input I)
    (word.val.testBit J.val) P b t le_rfl hT hE
  refine ⟨hS,hRead,?_⟩
  have he : inputAddress (packedCodec q n k (activeRank s I J word))=I := by rw [activeRank_decode]; rfl
  rw [←rankTick_exact,he]
  rcases h with hA|hR
  · exact (rankTick_accept M (readInput input I) s I J word choice hA).trans (by rw [hA]; rfl)
  · exact (rankTick_reject M (readInput input I) s I J word choice hR).trans (by rw [hR]; rfl)

end P13.Diagnostics.Indexed.PhysicalAdapter
