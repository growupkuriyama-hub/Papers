import P13.PhysicalCounting.FlaggedSurveyBank

/-! Read the flag from the actual returned payload. Equal-length
row decompositions of that tape must agree, so the returned
bit is unique and cannot depend on a guessed auxiliary bank. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def ReturnedSurveyBit {C n : ℕ} (L : FlaggedSurveyLayout C)
    (origin width : ℕ) (bit : Bool) (cfg : Config (12*L.control+1) n) : Prop :=
  ∃ (t : ℕ→Symbol) (ws : List (Row C)),
    cfg=alignedAt AcceptReturn.returnPC 0 origin t ∧
    ws.length=width ∧ Rows t (origin+1) ws ∧ t origin=marker ∧ t (origin+1+C*width)=marker ∧
    value (column L.flag ws)=(if bit then 1 else 0)

theorem at_return_bit_iff {C n : ℕ} (L : FlaggedSurveyLayout C)
    (origin width : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (actual requested : Bool)
    (hLen : ws.length=width) (hRows : Rows t (origin+1) ws)
    (hLeft : t origin=marker) (hRight : t (origin+1+C*width)=marker)
    (hBit : value (column L.flag ws)=(if actual then 1 else 0)) :
    ReturnedSurveyBit (n:=n) L origin width requested (alignedAt AcceptReturn.returnPC 0 origin t) ↔
      requested=actual := by
  constructor
  · rintro ⟨u,zs,hU,hN,hData,_,_,hV⟩
    have hT := congrArg bankTape hU
    change some t=some u at hT
    have hTu := Option.some.inj hT
    subst u
    have hs := same_rows hRows hData (hLen.trans hN.symm)
    rw [←hs,hBit] at hV
    cases actual <;> cases requested <;> simp_all
  · rintro rfl
    exact ⟨t,ws,rfl,hLen,hRows,hLeft,hRight,hBit⟩

theorem flagged_scan_base {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (x : Fin (n*(m*w))→Bool) (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source target : WalkV n m b) (depth expected count : ℕ) (old requested : Bool)
    (bank : FlaggedScanBank L w width source target depth expected 0 count old ws)
    (hRows : Rows t (origin+1) ws) (hl : t origin=marker) (hr : t (origin+1+C*width)=marker) :
    FlaggedPost L x (origin+1+C*width) 11 origin t (ReturnedSurveyBit L origin width requested) ↔
      count=expected ∧ requested=old := by
  have hf := flagged_final_return_iff L x origin t ws hl hRows
    (by rwa [bank.scan.widthReady]) (ReturnedSurveyBit L origin width requested)
  rw [bank.scan.widthReady,bank.scan.countReady,bank.scan.expectedReady] at hf
  exact hf.trans (and_congr Iff.rfl (at_return_bit_iff L origin width t ws old requested
    bank.scan.widthReady hRows hl hr bank.flagReady))

end P13.Diagnostics.Indexed.PhysicalAdapter
