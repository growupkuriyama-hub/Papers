import P11.TwoTrackActionTable

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open SurveyTape Flagged Outgoing

private def cell (i : Fin 5) : Fin slots := ⟨2*(i.val+2)+1,by
  have := i.isLt
  change 2*(i.val+2)+1<16
  omega⟩

private def patch : PatchSlots where
  col := cell
  injective := by
    intro x y h
    apply Fin.ext
    have he := congrArg Fin.val h
    change 2*(x.val+2)+1=2*(y.val+2)+1 at he
    omega
  notZero := by decide
  notDim := by decide

private def addressed : AddressedPatch where
  patch := patch
  width := ⟨15,by decide⟩
  widthAway := by decide

private def query : InputQuerySlots addressed where
  address := ⟨1,by decide⟩
  scratch := ⟨3,by decide⟩
  notZero := by decide
  notDim := by decide
  notAddress := by decide
  notIndex := by decide
  notWidth := by decide
  notTarget := by decide

private def ctrl : ControlObservationSlots query where
  counter := ⟨14,by decide⟩
  notZero := by decide
  notDim := by decide
  notAddress := by decide
  notIndex := by decide
  notWidth := by decide
  notTarget := by decide

private def lane (word j addr ordinal : ℕ) (odd : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=34 then Counter.marker
  else if 2≤p ∧ p<34 then
    let col := (p-2)%8
    let x := if odd then
      (if col=0 then addr else if col=2 then j else if col=6 then word else if col=7 then 3 else 15)
      else if col=1 then 0 else if col=2 then 9 else if col=7 then ordinal else 7
    Counter.payload (x.testBit ((p-2)/8))
  else blank

private def input : Fin 2 → Bool := fun j => j.val==1

private def original : Program 3 2 where
  initial := 0
  action p sym bit choice :=
    if p=2 ∧ sym=.bit true ∧ bit=false then
      if choice=1 then .next 1 true .left .right else .reject
    else .accept

private def check (ordinal : ℕ) (goal : Fin 4)
    (want : Option (Fin ((instructionTags 3)^2))) : Bool :=
  let m := compile (sourceTableCommand original (by decide) addressed query ctrl)
  let step := unboundedStep m input
  let t := PreservedStride.weave (lane 13 1 goal.val ordinal false) (lane 13 1 goal.val ordinal true)
  let pre := decodedReadStart (q:=3) (by decide) ctrl.counter (3 : Fin 4) 1 t
  let initial := encode (mapConfig (leftPC (r:=(instructionTags 3)^2)) pre)
  let finished u :=
    match u with
    | some (some (q,_,_,_)) =>
      match phaseCodec _ q with
      | .inl q => dispatchExit (q:=decodedReadSize 3) (r:=(instructionTags 3)^2) q
      | _ => false
    | some none => true
    | _ => false
  let p := (List.range 17000).foldl (fun p tick =>
    let u := if finished p then p else step p (rightPC (q:=2) (0 : Fin 1))
    match u with
    | some (some (q,i,j,t)) =>
      if tick%72=0 then
        let buf := (List.range 145).toArray.map t
        some (some (q,i,j,fun k => buf[k]?.getD false))
      else u
    | _ => u) initial
  match p,want with
  | some (some (q,i,j,_)),some w =>
    match phaseCodec _ q with
    | .inl z => finished p && z==rightPC (q:=decodedReadSize 3) w && i==goal && j==8
    | _ => false
  | some none,none => true
  | _,_ => false

private def expected : Fin ((instructionTags 3)^2) :=
  tablePack 2 (fun a => instructionTag (if a=0 then .reject else .next 1 true .left .right))

example : check 2 2 (some expected)=true := by native_decide
example : check 2 3 (some expected)=false := by native_decide
example : check 9 2 none=true := by native_decide
example : tagInstruction (tableUnpack 2 expected 0)=Instruction.reject := by simp [expected,tableUnpack_pack]
example : tagInstruction (tableUnpack 2 expected 1)=Instruction.next 1 true .left .right := by simp [expected,tableUnpack_pack]
