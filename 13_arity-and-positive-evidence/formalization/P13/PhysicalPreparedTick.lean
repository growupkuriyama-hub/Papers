import P13.PhysicalWriteExit
import P13.PhysicalBankBoundary
import P13.PhysicalTwoHeads
import P13.PackedOrdinalStep

/-! A prepared successful packed source tick: update the work
word, cross the bank separator, and update both recorded heads.
The instruction has already been selected and its input banks
are populated. Blank-start orchestration is a separate layer. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

abbrev HeadTailWidth := 2+HeadPairWidth
abbrev PreparedWidth := ReadWriteWidth+HeadTailWidth

def headTail (di dj : Direction) : Source HeadTailWidth 1 :=
  link enterNextBank (bothHeads di dj) nextBankExit (fun _ => (bothHeads di dj).initial)

def preparedTick (v : Bool) (di dj : Direction) : Source PreparedWidth 1 :=
  link (bankReadWrite v) (headTail di dj) writeExit (fun _ => (headTail di dj).initial)

def preparedStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    UnboundedState (controlSize PreparedWidth) n :=
  encode (mapConfig leftPC (writeSourceStart i b t))

def preparedEnd {n : ℕ} (dj : Direction) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    UnboundedState (controlSize PreparedWidth) n :=
  encode (mapConfig rightPC (mapConfig rightPC (headsEnd dj i b t)))

private theorem trace_up {q n c B B' : ℕ} {M : Source q c} {input : Fin n→Bool}
    {p : Config q n} {as : List (Fin c)} (h : BoundedTrace M input B p as) (hB : B≤B') :
    BoundedTrace M input B' p as := by
  induction h with
  | nil hp => exact .nil (hp.trans hB)
  | cons hp _ ih => exact .cons (hp.trans hB) ih

private theorem first_read {q n c : ℕ} {M : Source q c} {input : Fin n→Bool}
    {exit : Fin q→Bool} {p z : Config q n} {as : List (Fin c)} (h : FirstExit M input exit p as z) :
    read (TwoTrack.step M input) p as=z := by
  induction h with
  | done => rfl
  | more _ _ ih => exact ih

theorem compiled_prepared_active_tick {q c n k : ℕ} (M : Program q c) (input : Fin n→Bool)
    (physicalInput : Fin (n+2)) (choice : Fin c)
    (s s' : Fin q) (I I' : Fin (n+2)) (J J' : Fin (k+1)) (word : Fin (2^(k+1)))
    (v : Bool) (di dj : Direction)
    (hInstruction : M.action s (readInput input I) (word.val.testBit J.val) choice=.next s' v di dj)
    (hMoveI : move di I=some I') (hMoveJ : move dj J=some J')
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
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (outData : List (Row 8)) (outHeads : List (Row 6)),
      as.length≤4*(timeW+1+(8*data.length+1)+1+(6*(4*(6*heads.length)+3)+1)) ∧
      Within (compile (preparedTick v di dj)) input (2*B+1) (preparedStart physicalInput b t) as ∧
      read (unboundedStep (compile (preparedTick v di dj)) input) (preparedStart physicalInput b t) as =
        preparedEnd dj physicalInput b₂ u ∧
      Rows u (b+1) outData ∧ outData.length=data.length ∧
      Rows u (b₂+1) outHeads ∧ outHeads.length=heads.length ∧
      value (column 7 outData)=(packedWrite word J v).val ∧
      value (column 1 outHeads)=I'.val ∧ value (column 3 outHeads)=J'.val ∧
      packedOrdinalStep M input (activeRank s I J word) choice=
        activeRank s' I' J' (packedWrite word J v) := by
  let b₂ := b+1+8*data.length
  let B := b₂+1+6*heads.length
  obtain ⟨as,t',outData,hT,hS,hExit,hRows,hLen,hDataWord,hFrame⟩ :=
    bank_read_write_first input physicalInput b t data word J v hZ hI hM hQ hOne hCopy hWord hW hLeft hData hMid
  have hMid' : t' b₂=marker := (hFrame _ (.inr (by dsimp [b₂]; omega))).trans hMid
  have hEnd' : t' B=marker := (hFrame _ (.inr (by dsimp [b₂,B]; omega))).trans hRight
  have hHeads' : Rows t' (b₂+1) heads := hHeads.congr (fun c h₀ _ => hFrame c (.inr (by change b+1+8*data.length+1≤c at h₀; omega)))
  obtain ⟨hCross,hCrossS⟩ := enter_bank_trace input physicalInput (b+1) (8*data.length) t'
    (fun j hLo hHi => by
      obtain ⟨z,hP⟩ := rows_payload hRows j hLo (by rw [hLen]; exact hHi)
      rw [hP]
      rfl) hMid'
  obtain ⟨bs,u,outHeads,hB,hHS,hHExit,hHRows,hHLen,hIV,hJV,_,_,_,hHFrame⟩ :=
    both_heads_valid_trace di dj input physicalInput b₂ t' heads I I' J J' hMoveI hMoveJ
      hOneH hi hNi hj hNj hMid' hHeads' hEnd'
  let resume := fun (_ : Fin 2) => (bothHeads di dj).initial
  have hResume : resumeConfig resume (bankCursor 1 physicalInput (b₂+1) t')=headsStart di physicalInput b₂ t' := rfl
  have hCross' := trace_up hCrossS (B':=B) (by dsimp [B,b₂]; omega)
  obtain ⟨hTailS,_⟩ := hCross.chain_bounded enterNextBank (bothHeads di dj) nextBankExit
    resume input (0 : Fin 1) hCross' (hResume.symm ▸ hHS)
  have hTailExit := linked_first_exit enterNextBank (bothHeads di dj) nextBankExit
    (secondExit (nodeExit headDone)) resume input (0 : Fin 1) hCross (hResume.symm ▸ hHExit)
  let resume' := fun (_ : Fin ReadWriteWidth) => (headTail di dj).initial
  have hResume' : resumeConfig resume' (writeSourceEnd v physicalInput b t')=
      mapConfig leftPC (bankCursor 0 physicalInput (b+1) t') := rfl
  have hS' := trace_up hS (B':=B) (by dsimp [B,b₂]; omega)
  obtain ⟨hTotal,_⟩ := hExit.chain_bounded (bankReadWrite v) (headTail di dj) writeExit
    resume' input (0 : Fin 1) hS' (hResume'.symm ▸ hTailS)
  have hExact := linked_first_exit (bankReadWrite v) (headTail di dj) writeExit
    (secondExit (secondExit (nodeExit headDone))) resume' input (0 : Fin 1) hExit (hResume'.symm ▸ hTailExit)
  have hRows' : Rows u (b+1) outData := hRows.congr (fun p _ hHi =>
    hHFrame p (.inl (by dsimp [b₂]; rw [hLen] at hHi; omega)))
  refine ⟨expand (as++0::(List.replicate (8*data.length+1) 0++0::bs)),u,outData,outHeads,
    ?_,hTotal.expand,?_,hRows',hLen,hHRows,hHLen,hDataWord,hIV,hJV,?_⟩
  · rw [Counter.expand_length,List.length_append,List.length_cons,List.length_append,List.length_replicate,
      List.length_cons]
    apply Nat.mul_le_mul_left
    exact (Nat.add_le_add hT (Nat.le_refl _)).trans (by omega)
  · exact (read_expand _ _ _ _).trans (congrArg encode (first_read hExact))
  · have he : inputAddress (packedCodec q n k (activeRank s I J word))=I := by
      rw [activeRank_decode]; rfl
    rw [←rankTick_exact,he]
    exact rankTick_next M (readInput input I) s s' I I' J J' word choice v di dj hInstruction hMoveI hMoveJ

end P13.Diagnostics.Indexed.PhysicalAdapter
