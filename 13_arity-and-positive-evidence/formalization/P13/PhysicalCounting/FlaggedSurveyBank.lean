import P13.PhysicalCounting.FlaggedSurveyFinalReturn

/-! A flagged scan carries the declaration of the target and the
one-bit accumulator outside the delegated walk's work area. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value)

structure FlaggedScanGeometry {C : ℕ} (L : FlaggedSurveyLayout C) (n m b w width : ℕ) : Prop where
  scan : SurveyCountGeometry L.scan n m b w width
  targetSafe : OutsideEdgeWork L.scan.walk.edge L.target ∧ L.target∉L.scan.walk.mutables ∧ L.target≠L.scan.walk.goal
  flagSafe : OutsideEdgeWork L.scan.walk.edge L.flag ∧ L.flag∉L.scan.walk.mutables ∧ L.flag≠L.scan.walk.goal
  targetOutside : L.target∉L.scan.caller
  flagOutside : L.flag∉L.scan.caller
  targetNeFlag : L.target≠L.flag
  constantsAside : ∀ kv∈L.scan.walk.constants n m b w,kv.1≠L.flag

structure FlaggedScanBank {C n m b : ℕ} (L : FlaggedSurveyLayout C) (w width : ℕ)
    (source target : WalkV n m b) (depth expected remaining count : ℕ)
    (bit : Bool) (ws : List (Row C)) : Prop where
  scan : SurveyCountBank L.scan w width source depth expected remaining count ws
  targetReady : value (column L.target ws)=target.val
  flagReady : value (column L.flag ws)=(if bit then 1 else 0)

theorem FlaggedScanBank.decrement {C n m b w width : ℕ} {L : FlaggedSurveyLayout C}
    (geom : FlaggedScanGeometry L n m b w width) {source target : WalkV n m b}
    {depth expected remaining count : ℕ} {bit : Bool} {ws zs : List (Row C)}
    (bank : FlaggedScanBank L w width source target depth expected (remaining+1) count bit ws)
    (hLen : zs.length=ws.length) (hDec : value (column L.scan.remaining zs)+1=value (column L.scan.remaining ws))
    (keep : ∀ k,k≠L.scan.remaining→column k zs=column k ws) :
    FlaggedScanBank L w width source target depth expected remaining count bit zs := by
  refine ⟨bank.scan.decrement geom.scan hLen hDec keep,?_,?_⟩
  · rw [keep _ (fun h => geom.targetOutside (by simp [OrdinalSurveyLayout.caller,h])),bank.targetReady]
  · rw [keep _ (fun h => geom.flagOutside (by simp [OrdinalSurveyLayout.caller,h])),bank.flagReady]

theorem FlaggedScanBank.increment {C n m b w width : ℕ} {L : FlaggedSurveyLayout C}
    (geom : FlaggedScanGeometry L n m b w width) {source target : WalkV n m b}
    {depth expected remaining count : ℕ} {bit : Bool} {ws zs : List (Row C)}
    (bank : FlaggedScanBank L w width source target depth expected remaining count bit ws)
    (hCap : remaining+count+1≤P11.FixedTyping.LabelledGraph.Stream.Config.vertexWidth n m b)
    (hLen : zs.length=ws.length) (hInc : value (column L.scan.count zs)=value (column L.scan.count ws)+1)
    (keep : ∀ k,k≠L.scan.count→column k zs=column k ws) :
    FlaggedScanBank L w width source target depth expected remaining (count+1) bit zs := by
  refine ⟨bank.scan.increment geom.scan hCap hLen hInc keep,?_,?_⟩
  · rw [keep _ (fun h => geom.targetOutside (by simp [OrdinalSurveyLayout.caller,h])),bank.targetReady]
  · rw [keep _ (fun h => geom.flagOutside (by simp [OrdinalSurveyLayout.caller,h])),bank.flagReady]

theorem FlaggedScanBank.after_hit {C n m b w width : ℕ} {L : FlaggedSurveyLayout C}
    (geom : FlaggedScanGeometry L n m b w width) {source target : WalkV n m b}
    {depth expected remaining count : ℕ} {bit hit : Bool} {ws zs : List (Row C)}
    (bank : FlaggedScanBank L w width source target depth expected remaining count bit ws)
    (hLen : zs.length=width) (hFlag : value (column L.flag zs)=(if bit || hit then 1 else 0))
    (keep : ∀ k,OutsideEdgeWork L.scan.walk.edge k → k∉L.scan.walk.mutables →
        k≠L.flag → column k zs=column k ws) :
    FlaggedScanBank L w width source target depth expected remaining count (bit||hit) zs := by
  have hStatic : L.scan.walk.fixedBank n m b w zs :=
    L.scan.walk.fixed_transport _ _ _ _ _ _ bank.scan.fixed (fun kv hk =>
      let h := geom.scan.base.walk.constantsSafe kv hk
      keep kv.1 h.1 h.2 (geom.constantsAside kv hk))
  have hCaller : ∀ k∈L.scan.caller,column k zs=column k ws := by
    intro k hk
    have hc := geom.scan.base.callerSafe k hk
    exact keep k hc.1 hc.2.1 (fun he => geom.flagOutside (he ▸ hk))
  exact ⟨bank.scan.reframe hLen hStatic hCaller,
    (congrArg value (keep L.target geom.targetSafe.1 geom.targetSafe.2.1 geom.targetNeFlag)).trans bank.targetReady,
    hFlag⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
