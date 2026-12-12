import P11.TwoTrackSourceAction

/-! All nondeterministic source instructions can be observed once
and handed to a deterministic caller in one finite tag. The size
depends only on the fixed source program, not on input length.
This is useful for testing that *none* of the choices is an edge. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open P11.FixedTyping.LabelledGraph
open Counter (value)
open Wide (column)

private def joinDigit {b c : ℕ} (t : Fin (b^c)) (z : Fin b) : Fin (b^(c+1)) :=
  Fin.cast (by rw [pow_succ]) (tagPC t z)

private def splitDigit {b c : ℕ} (t : Fin (b^(c+1))) : Fin (b^c) × Fin b :=
  (finProdFinEquiv (m:=b^c) (n:=b)).symm (Fin.cast (by rw [pow_succ]) t)

@[simp] private theorem splitDigit_join {b c : ℕ} (t : Fin (b^c)) (z : Fin b) :
    splitDigit (b:=b) (c:=c) (joinDigit t z)=(t,z) := by
  unfold splitDigit joinDigit
  rw [show Fin.cast _ (Fin.cast _ (tagPC t z))=tagPC t z from rfl]
  exact Equiv.symm_apply_apply _ _

def tablePack {b : ℕ} : (c : ℕ) → (Fin c → Fin b) → Fin (b^c)
  | 0, _ => ⟨0,by simp⟩
  | c+1, f => joinDigit (tablePack c (fun x => f x.succ)) (f 0)

def tableUnpack {b : ℕ} : (c : ℕ) → Fin (b^c) → Fin c → Fin b
  | 0, _, j => j.elim0
  | c+1, t, j =>
    let d := splitDigit (b:=b) (c:=c) t
    Fin.cases d.2 (tableUnpack c d.1) j

theorem tableUnpack_pack {b : ℕ} (c : ℕ) (f : Fin c → Fin b) :
    tableUnpack c (tablePack c f)=f := by
  induction c with
  | zero => funext j; exact j.elim0
  | succ c ih =>
    funext j
    simp only [tablePack,tableUnpack,splitDigit_join]
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · simpa only [Fin.cases_succ] using congrFun (ih (fun x => f x.succ)) k

def tabulatedActions {q c : ℕ} (M : Program q c) (p : Fin q) (x : InputSymbol) (b : Bool) :
    Fin ((instructionTags q)^c) :=
  tablePack c (fun a => instructionTag (M.action p x b a))

@[simp] theorem tabulated_action {q c : ℕ} (M : Program q c) (p : Fin q) (x : InputSymbol)
    (b : Bool) (a : Fin c) :
    tagInstruction (tableUnpack c (tabulatedActions M p x b) a)=M.action p x b a := by
  rw [tabulatedActions,tableUnpack_pack,tagInstruction_instructionTag]

def selectActionTable {q c : ℕ} (M : Program q c) (p : Fin (decodedReadSize q))
    (x : InputSymbol) (_ : Fin 1) : Option (Fin ((instructionTags q)^c)) :=
  match decodedPayload p with
  | none => none
  | some (st,b) => some (tabulatedActions M st x b)

def sourceTableCommand {q c : ℕ} (M : Program q c) (hq : 0<q)
    (r : AddressedPatch) (a : InputQuerySlots r) (s : ControlObservationSlots a) :
    Source (decodedReadSize q+(instructionTags q)^c) 3 :=
  dispatch (decodedReadCommand q hq s.counter r a) 0 decodedReadExit (selectActionTable M)

theorem source_table_replay {q c n N base W : ℕ} (M : Program q c) (r : AddressedPatch)
    (a : InputQuerySlots r) (s : ControlObservationSlots a)
    (inp : Fin n → Bool) (i goal : Fin (n+2)) (B : Bank N base W) (j : ℕ) (hj : j<W)
    (hAddr : value (column a.address B.rows)=goal.val)
    (hIdx : value (column r.patch.index B.rows)=j)
    (hWidth : value (column r.width B.rows)=W-1)
    (st : Fin q) (hState : value (column s.counter B.rows)=st.val) :
    ∃ (w : List (Fin 3)) (V : Bank N base W),
      w.length≤4*(slots*W)+i.val+12+
        (q+goal.val+1+2*(W-j)+3)*(4*(slots*W)+3) ∧
      FirstExit (sourceTableCommand M (by omega) r a s) inp dispatchExit
        (mapConfig leftPC (decodedReadStart (by omega) s.counter i base B.tape)) w
        (some (some (rightPC (tabulatedActions M st (readInput inp goal)
          ((value (column r.patch.target B.rows)).testBit j)),goal,2*(base+1),V.tape))) ∧
      BoundedTrace (sourceTableCommand M (by omega) r a s) inp (2*(base+1+C*W))
        (mapConfig leftPC (decodedReadStart (by omega) s.counter i base B.tape)) w ∧
      ∀ p, p≠s.counter → p≠a.scratch → p≠r.patch.reverseIndex → p≠r.patch.copy →
        column p V.rows=column p B.rows := by
  let hq : 0<q := Nat.zero_lt_of_lt st.isLt
  obtain ⟨ws,V,hl,hf,hb,hk⟩ := decoded_observations_replay hq r a s inp i goal B j hj hAddr hIdx hWidth
  rw [hState] at hf
  let b := (value (column r.patch.target B.rows)).testBit j
  let p := observationPC r (decodedOrdinal q st.val) b
  change FirstExit _ _ _ _ ws (some (some (p,goal,2*(base+1),V.tape))) at hf
  have ha : selectActionTable M p (readInput inp goal) (0 : Fin 1) =
      some (tabulatedActions M st (readInput inp goal) b) := by
    simp only [selectActionTable,p,observationPC,decodedPayload_done,
      decodedOrdinal_payload _ st.isLt,dif_pos st.isLt]
  obtain ⟨he,hs⟩ := hf.thenDispatch hb 0 (selectActionTable M) 0 _ ha
  refine ⟨ws.map leftPC++[rightPC 0],V,?_,he,hs,hk⟩
  simp only [List.length_append,List.length_map,List.length_singleton,Nat.add_mul] at hl ⊢
  omega

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
