import P13.PhysicalCounting.OrdinalSurveyInclude

/-! The rank bound for the physical outer scan is on the sum
of the number already counted and the ordinals left, not on a
guessed count. That makes the inclusion increment carry-free. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph.Stream.Config
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value)

structure SurveyCountGeometry {C : ℕ} (L : OrdinalSurveyLayout C) (n m b w width : ℕ) : Prop where
  base : OrdinalSurveyGeometry L n m b w width
  reserved : ∀ kv∈L.walk.constants n m b w,kv.1≠L.remaining ∧ kv.1≠L.count

structure SurveyCountBank {C n m b : ℕ} (L : OrdinalSurveyLayout C) (w width : ℕ)
    (source : WalkV n m b) (depth expected remaining count : ℕ) (ws : List (Row C)) : Prop where
  widthReady : ws.length=width
  fixed : L.walk.fixedBank n m b w ws
  sourceReady : value (column L.source ws)=source.val
  depthReady : value (column L.depth ws)=depth
  expectedReady : value (column L.expected ws)=expected
  remainingReady : value (column L.remaining ws)=remaining
  countReady : value (column L.count ws)=count
  cap : remaining+count≤vertexWidth n m b

theorem SurveyCountBank.decrement {C n m b w width : ℕ} {L : OrdinalSurveyLayout C}
    (geom : SurveyCountGeometry L n m b w width)
    {source : WalkV n m b} {depth expected remaining count : ℕ} {ws zs : List (Row C)}
    (bank : SurveyCountBank L w width source depth expected (remaining+1) count ws)
    (hLen : zs.length=ws.length) (hDec : value (column L.remaining zs)+1=value (column L.remaining ws))
    (keep : ∀ k,k≠L.remaining→column k zs=column k ws) :
    SurveyCountBank L w width source depth expected remaining count zs := by
  have hd := geom.base.callerDistinct
  have hs : L.source≠L.remaining := fun h => by simp [OrdinalSurveyLayout.caller,h] at hd
  have hD : L.depth≠L.remaining := fun h => by simp [OrdinalSurveyLayout.caller,h] at hd
  have he : L.expected≠L.remaining := fun h => by simp [OrdinalSurveyLayout.caller,h] at hd
  have hc : L.count≠L.remaining := fun h => by simp [OrdinalSurveyLayout.caller,h] at hd
  refine ⟨hLen.trans bank.widthReady,L.walk.fixed_transport n m b w ws zs bank.fixed
    (fun kv hk => keep kv.1 (geom.reserved kv hk).1),?_,?_,?_,?_,?_,?_⟩
  · rw [keep _ hs,bank.sourceReady]
  · rw [keep _ hD,bank.depthReady]
  · rw [keep _ he,bank.expectedReady]
  · rw [bank.remainingReady] at hDec; omega
  · rw [keep _ hc,bank.countReady]
  · have := bank.cap; omega

theorem SurveyCountBank.increment {C n m b w width : ℕ} {L : OrdinalSurveyLayout C}
    (geom : SurveyCountGeometry L n m b w width)
    {source : WalkV n m b} {depth expected remaining count : ℕ} {ws zs : List (Row C)}
    (bank : SurveyCountBank L w width source depth expected remaining count ws)
    (hCap : remaining+count+1≤vertexWidth n m b)
    (hLen : zs.length=ws.length) (hInc : value (column L.count zs)=value (column L.count ws)+1)
    (keep : ∀ k,k≠L.count→column k zs=column k ws) :
    SurveyCountBank L w width source depth expected remaining (count+1) zs := by
  have hd := geom.base.callerDistinct
  have hs : L.source≠L.count := fun h => by simp [OrdinalSurveyLayout.caller,h] at hd
  have hD : L.depth≠L.count := fun h => by simp [OrdinalSurveyLayout.caller,h] at hd
  have he : L.expected≠L.count := fun h => by simp [OrdinalSurveyLayout.caller,h] at hd
  have hr : L.remaining≠L.count := fun h => by simp [OrdinalSurveyLayout.caller,h] at hd
  refine ⟨hLen.trans bank.widthReady,L.walk.fixed_transport n m b w ws zs bank.fixed
    (fun kv hk => keep kv.1 (geom.reserved kv hk).2),?_,?_,?_,?_,?_,by omega⟩
  · rw [keep _ hs,bank.sourceReady]
  · rw [keep _ hD,bank.depthReady]
  · rw [keep _ he,bank.expectedReady]
  · rw [keep _ hr,bank.remainingReady]
  · rw [hInc,bank.countReady]

theorem SurveyCountBank.reframe {C n m b w width : ℕ} {L : OrdinalSurveyLayout C}
    {source : WalkV n m b} {depth expected remaining count : ℕ} {ws zs : List (Row C)}
    (bank : SurveyCountBank L w width source depth expected remaining count ws)
    (hLen : zs.length=width) (hFixed : L.walk.fixedBank n m b w zs)
    (hKeep : ∀ k∈L.caller,column k zs=column k ws) :
    SurveyCountBank L w width source depth expected remaining count zs := by
  refine ⟨hLen,hFixed,?_,?_,?_,?_,?_,bank.cap⟩
  · rw [hKeep _ (by simp [OrdinalSurveyLayout.caller]),bank.sourceReady]
  · rw [hKeep _ (by simp [OrdinalSurveyLayout.caller]),bank.depthReady]
  · rw [hKeep _ (by simp [OrdinalSurveyLayout.caller]),bank.expectedReady]
  · rw [hKeep _ (by simp [OrdinalSurveyLayout.caller]),bank.remainingReady]
  · rw [hKeep _ (by simp [OrdinalSurveyLayout.caller]),bank.countReady]

end P13.Diagnostics.Indexed.PhysicalAdapter
