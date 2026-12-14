import P13.PhysicalCounting.FleischerJackBlankShapeDecision

open P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape TwoTrack TwoTrack.Wide

private def good : DfaSourceFields := ⟨⟨2,1,1,[false,true,true,false]⟩,1⟩
private def badShape : DfaSourceFields := ⟨⟨2,1,1,[false,true,true]⟩,1⟩

private def lengthResult (F : DfaSourceFields) (verdict : Bool) : Prop :=
  let raw := encodeSourceFields F
  ∃ (t : ℕ→Symbol) (as : List (Fin 1)) (p : Fin (virtualControls blankSourceLengthDecision))
    (j : Fin (raw.length+2)), blankSourceLengthBad p=verdict ∧
      FirstExit blankSourceLengthDecision (listInput raw) blankSourceLengthExit
        (initial blankSourceLengthDecision) as (bankAt p j diagnosticOrigin t)

example : lengthResult good false := by
  obtain ⟨flag,t,_,as,p,j,_,_,_,_,hOK,hFlag,_,_,_,_,_,_,_,_,_,hExit,_⟩ :=
    blank_source_length_decision_first (parse_encode_source good)
  exact ⟨t,as,p,j,hFlag.trans (hOK.mpr (by decide)),hExit⟩

example : lengthResult badShape true := by
  obtain ⟨flag,t,_,as,p,j,_,_,_,_,hOK,hFlag,_,_,_,_,_,_,_,_,_,hExit,_⟩ :=
    blank_source_length_decision_first (parse_encode_source badShape)
  have hB : flag=true := by
    cases flag
    · exact False.elim ((by decide : ¬(3=2*(1*1)+2)) (hOK.mp rfl))
    · rfl
  exact ⟨t,as,p,j,hFlag.trans hB,hExit⟩
