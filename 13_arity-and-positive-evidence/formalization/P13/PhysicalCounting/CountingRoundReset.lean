import P13.PhysicalCounting.CountingRoundSurveyCall

/-! Prepare the nested survey for the selected target. The three
copies set exactly the ordinal count, recorded count, and hit bit;
the layer count and the outer accumulated count survive. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph.Stream
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

def roundResetRows {C : ℕ} (L : CountingRoundLayout C) (ws : List (Row C)) :
    List (Row C) × List (Row C) × List (Row C) :=
  let S := L.survey.scan
  let z := S.walk.edge.zero
  let a := (evaluate .copy S.walk.vertexCount S.remaining false ws).2
  let b := (evaluate .copy z S.count false a).2
  let c := (evaluate .copy z L.survey.flag false b).2
  (a,b,c)

theorem round_reset_bank {C n m b w width : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source target : WalkV n m b) (depth : ℕ) (ws : List (Row C))
    (hLen : ws.length=width) (hFixed : L.survey.scan.walk.fixedBank n m b w ws)
    (hs : value (column L.survey.scan.source ws)=source.val)
    (ht : value (column L.survey.target ws)=target.val)
    (hd : value (column L.survey.scan.depth ws)=depth)
    (he : value (column L.survey.scan.expected ws)=(layer (adjacencyStep (ordinalEdge d)) source depth).card) :
    let out := (roundResetRows L ws).2.2
    FlaggedScanBank L.survey w width source target depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false out ∧
      SurveyKeeps L.survey ws out := by
  let S := L.survey.scan
  let z := S.walk.edge.zero
  let a := (evaluate .copy S.walk.vertexCount S.remaining false ws).2
  let b₁ := (evaluate .copy z S.count false a).2
  let c := (evaluate .copy z L.survey.flag false b₁).2
  have h1 (k : Fin C) (h : k≠S.remaining) : column k a=column k ws := other_column .copy _ _ _ _ _ h
  have h2 (k : Fin C) (h : k≠S.count) : column k b₁=column k a := other_column .copy _ _ _ _ _ h
  have h3 (k : Fin C) (h : k≠L.survey.flag) : column k c=column k b₁ := other_column .copy _ _ _ _ _ h
  have hk (k : Fin C) (h₁ : k≠S.remaining) (h₂ : k≠S.count) (h₃ : k≠L.survey.flag) :
      column k c=column k ws := (h3 k h₃).trans ((h2 k h₂).trans (h1 k h₁))
  have hKeep : SurveyKeeps L.survey ws c := fun k h => hk k h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  have hTar : ReadOnlySurveyCol L.survey L.survey.target :=
    ⟨geom.survey.targetSafe.1,geom.survey.targetSafe.2.1,geom.survey.targetSafe.2.2,
      fun h => geom.survey.targetOutside (by simp [OrdinalSurveyLayout.caller,h]),
      fun h => geom.survey.targetOutside (by simp [OrdinalSurveyLayout.caller,h]),geom.survey.targetNeFlag⟩
  have hFixedOut : S.walk.fixedBank n m b w c := by
    apply S.walk.fixed_transport _ _ _ _ _ _ hFixed
    intro kv h
    have hr := geom.survey.scan.reserved kv h
    exact hk kv.1 hr.1 hr.2 (geom.survey.constantsAside kv h)
  have hzPair : (z,0)∈S.walk.constants n m b w := by simp [OracleWalkLayout.constants,z]
  have hzRes := geom.survey.scan.reserved _ hzPair
  have hz : value (column z ws)=0 := hFixed _ hzPair
  have hRemCount : S.remaining≠S.count := fun h => by
    have hh := geom.survey.scan.base.callerDistinct
    change L.survey.scan.remaining=L.survey.scan.count at h
    simp [OrdinalSurveyLayout.caller,h] at hh
  have hRemFlag : S.remaining≠L.survey.flag :=
    fun h => geom.survey.flagOutside (by rw [←h]; simp [OrdinalSurveyLayout.caller,S])
  have hCountFlag : S.count≠L.survey.flag :=
    fun h => geom.survey.flagOutside (by rw [←h]; simp [OrdinalSurveyLayout.caller,S])
  change FlaggedScanBank L.survey w width source target depth _ _ 0 false c ∧ SurveyKeeps L.survey ws c
  refine ⟨⟨⟨?_,hFixedOut,?_,?_,?_,?_,?_,by simp⟩,?_,?_⟩,hKeep⟩
  · simp only [c,b₁,a,eval_length,hLen]
  · exact (congrArg value (hKeep _ geom.sourceReadOnly)).trans hs
  · exact (congrArg value (hKeep _ geom.depthReadOnly)).trans hd
  · exact (congrArg value (hKeep _ geom.priorReadOnly)).trans he
  · change value (column S.remaining c)=vertexWidth n m b
    rw [h3 _ hRemFlag,h2 _ hRemCount,copy_destination]
    exact hFixed (S.walk.vertexCount,vertexWidth n m b) (by simp [OracleWalkLayout.constants,S])
  · change value (column S.count c)=0
    rw [h3 _ hCountFlag,copy_destination,h1 z hzRes.1,hz]
  · exact (congrArg value (hKeep _ hTar)).trans ht
  · change value (column L.survey.flag c)=0
    rw [copy_destination,h2 z hzRes.2,h1 z hzRes.1,hz]

theorem round_reset_reports {C n : ℕ} (L : CountingRoundLayout C) (x : Fin n→Bool)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    let K := 4*(C*ws.length)+3
    let cap := origin+1+C*ws.length
    ∃ (t₁ t₂ t₃ : ℕ→Symbol) (f₁ f₂ f₃ : Fin 2),
      Block.Report (L.block 2) x cap origin t f₁ origin t₁ K ∧
      Block.Report (L.block 3) x cap origin t₁ f₂ origin t₂ K ∧
      Block.Report (L.block 4) x cap origin t₂ f₃ origin t₃ K ∧
      Rows t₃ (origin+1) (roundResetRows L ws).2.2 ∧ t₃ origin=marker ∧ t₃ cap=marker := by
  let S := L.survey.scan
  let A : Wide.Command C := ⟨.copy,S.walk.vertexCount,S.remaining,false⟩
  let B : Wide.Command C := ⟨.copy,S.walk.edge.zero,S.count,false⟩
  let D : Wide.Command C := ⟨.copy,S.walk.edge.zero,L.survey.flag,false⟩
  obtain ⟨t₁,hA,ha,hL₁,hR₁⟩ := arithmetic_bank_report A x origin t ws hl hw hr
  have hN₁ := eval_length A.mode A.src A.dst A.flag ws
  obtain ⟨t₂,hB,hb,hL₂,hR₂⟩ := arithmetic_bank_report B x origin t₁
    (evaluate A.mode A.src A.dst A.flag ws).2 hL₁ ha (by rw [hN₁]; exact hR₁)
  have hN₂ := (eval_length B.mode B.src B.dst B.flag (evaluate A.mode A.src A.dst A.flag ws).2).trans hN₁
  obtain ⟨t₃,hD,hc,hL₃,hR₃⟩ := arithmetic_bank_report D x origin t₂
    (evaluate B.mode B.src B.dst B.flag (evaluate A.mode A.src A.dst A.flag ws).2).2
    hL₂ hb (by simpa only [hN₂,hN₁] using hR₂)
  rw [hN₁] at hB
  rw [hN₂] at hD hR₃
  exact ⟨t₁,t₂,t₃,_,_,_,hA,hB,hD,hc,hL₃,hR₃⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
