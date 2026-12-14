import P13.PhysicalCounting.DiagnosticRawValidated

open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns

private theorem rejectFew (x : List Bool) (h : x.count false < 3) :
    ¬Accepts validatedFooterMachine (listInput x) (preparedCap x.length) := by
  intro ha
  obtain ⟨F,hF,_,_⟩ := (validated_raw_exact x).mp ha
  have ht := (parse_footer_some_iff_three_separators x).mp (by rw [←hF,parse_table_footer]; rfl)
  omega

example : ¬Accepts validatedFooterMachine (listInput []) (preparedCap 0) := rejectFew [] (by decide)
example : ¬Accepts validatedFooterMachine (listInput [true,false,true,true]) (preparedCap 4) :=
  rejectFew [true,false,true,true] (by decide)
example : ¬Accepts validatedFooterMachine (listInput [false,true,true,false,true]) (preparedCap 5) :=
  rejectFew [false,true,true,false,true] (by decide)
#check @validated_raw_short_exact
#check @validated_fleischer_jack_input
