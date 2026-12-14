import P13.PhysicalCounting.FleischerJackJobFields

open P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns

private def job (p a n : ℕ) : BankNumbers :=
  fun k => if k=initN then n else if k=fjStateLayerCol then p-1
    else if k=fjLabelLayerCol then a else if k=fjDivOneCol then 1 else 0

private def fields (p a n : ℕ) : ℕ×ℕ×ℕ×ℕ :=
  let v := fjJobDecoded (job p a n)
  (v fjReadState,v fjStateLayerCol,v fjReadLetter,v fjLabelLayerCol)

#guard fields 0 0 1 == (0,0,0,0)
#guard fields 8 5 3 == (2,1,1,2)
#guard fields 9 7 3 == (2,2,2,1)
