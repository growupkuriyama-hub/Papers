import P13.PhysicalCounting.FleischerJackPayloadIndex

open P13.Diagnostics.Indexed.PhysicalAdapter

private def input (i : ℕ) : BankNumbers :=
  fun k => if k=fjRowSpanCol then fjLabels 3 2*fjWidth 3 else if k=fjOutWidthCol then fjWidth 3
    else if k=fjBitRemainderCol then i else if k=fjDivOneCol then 1 else 0

private def decoded (i : ℕ) : ℕ×ℕ×ℕ :=
  let v := fjPayloadDecoded (input i)
  (v fjOutRowCol,v fjOutLabelCol,v fjBitRemainderCol)

#guard decoded 0 == (0,0,0)
#guard decoded 33 == (1,0,1)
#guard decoded 319 == (9,7,3)
