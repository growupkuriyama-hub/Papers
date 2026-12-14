import P13.PhysicalCounting.FleischerJackStandardSourceValidator

open P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape TwoTrack

private def good : DfaSourceFields := ⟨⟨1,1,1,[false,true]⟩,0⟩
private def tooWide : DfaSourceFields := ⟨⟨1,1,2,[false,false,true]⟩,0⟩

private theorem standard_iff (raw : List Bool) :
    Reach (unboundedStep standardRawSourceMachine (listInput raw)) (unboundedStart standardRawSourceMachine) none ↔
      (validateSourceFields raw).isSome=true :=
  (standard_raw_source_exact raw).trans (source_validator_exact_language raw).symm

example : Reach (unboundedStep standardRawSourceMachine (listInput (encodeSourceFields good)))
    (unboundedStart standardRawSourceMachine) none := (standard_iff _).mpr (by decide)

example : ¬Reach (unboundedStep standardRawSourceMachine (listInput (encodeSourceFields tooWide)))
    (unboundedStart standardRawSourceMachine) none := fun h =>
  (by decide : ¬(validateSourceFields (encodeSourceFields tooWide)).isSome=true) ((standard_iff _).mp h)

example (raw : List Bool) (as : List (Fin 2)) :
    Within standardRawSourceMachine (listInput raw) (standardRawSourceCap raw.length)
      (unboundedStart standardRawSourceMachine) as :=
  standard_raw_source_all_branches (listInput raw) as
