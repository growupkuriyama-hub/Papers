import P13.PhysicalCounting.CountingLayerAdvance

/-! When no layer fuel is left, prepare a matching-mode scan of
the saved sink. A successful subcall returns 1 exactly when the
sink is in the certified reachable layer. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph.Stream
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

theorem layer_final_prepare_on {C n m b w width N : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool)
    (source sink : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : LayerBank L w width d source sink depth 0 ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let cap := origin+1+C*width
    let K := 4*(C*width)+3
    ∃ t₁ t₂ t₃ u rows f₁ f₂ f₃ f₄,
      Block.Report (L.block 7) x cap origin t f₁ origin t₁ K ∧
      Block.Report (L.block 8) x cap origin t₁ f₂ origin t₂ K ∧
      Block.Report (L.block 9) x cap origin t₂ f₃ origin t₃ K ∧
      Block.Report (L.block 10) x cap origin t₃ f₄ origin u K ∧
      AlignedBank origin width u rows ∧ FlaggedScanBank L.finalScan w width source sink depth
        (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false rows := by
  let S := L.round.survey.scan
  obtain ⟨f₁,t₁,s₁,h₁,B₁,hValue,hKeep⟩ := aligned_copy L.sink L.round.survey.target x origin width t ws
    ⟨bank.rowsLength,hRows,hl,hr⟩
  have hS (k : Fin C) (hk : k∈S.caller) : k≠L.round.survey.target :=
    fun h => G.round.survey.targetOutside (h ▸ hk)
  have hFix := S.walk.fixed_transport n m b w ws s₁ bank.fixed
    (fun kv hk => hKeep _ (G.round.targetNotConstant kv hk))
  have hSource : value (column S.source s₁)=source.val := by
    rw [hKeep _ (hS _ (by simp [S,OrdinalSurveyLayout.caller])),bank.sourceReady]
  have hDepth : value (column S.depth s₁)=depth := by
    rw [hKeep _ (hS _ (by simp [S,OrdinalSurveyLayout.caller])),bank.depthReady]
  have hPrior : value (column S.expected s₁)=(layer (adjacencyStep (ordinalEdge d)) source depth).card := by
    rw [hKeep _ (hS _ (by simp [S,OrdinalSurveyLayout.caller])),bank.priorReady]
  have hTarget : value (column L.round.survey.target s₁)=sink.val := by rw [hValue,bank.sinkReady]
  obtain ⟨B₂,_⟩ := round_reset_bank L.round G.round d source sink depth s₁
    B₁.rowsLength hFix hSource hTarget hDepth hPrior
  obtain ⟨t₂,t₃,u,f₂,f₃,f₄,h₂,h₃,h₄,hData,hL,hR⟩ :=
    round_reset_reports L.round x origin t₁ s₁ B₁.leftMarker B₁.payload (by rw [B₁.rowsLength]; exact B₁.rightMarker)
  rw [B₁.rowsLength] at h₂ h₃ h₄ hR
  exact ⟨t₁,t₂,t₃,u,_,f₁,f₂,f₃,f₄,h₁,h₂,h₃,h₄,
    ⟨B₂.scan.widthReady,hData,hL,hR⟩,⟨B₂.scan,B₂.targetReady,B₂.flagReady⟩⟩

theorem layer_final_prepare {C n m b w width : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source sink : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : LayerBank L w width d source sink depth 0 ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let x := raw G.round.survey.scan.base.walk.stateFits d
    let cap := origin+1+C*width
    let K := 4*(C*width)+3
    ∃ t₁ t₂ t₃ u rows f₁ f₂ f₃ f₄,
      Block.Report (L.block 7) x cap origin t f₁ origin t₁ K ∧
      Block.Report (L.block 8) x cap origin t₁ f₂ origin t₂ K ∧
      Block.Report (L.block 9) x cap origin t₂ f₃ origin t₃ K ∧
      Block.Report (L.block 10) x cap origin t₃ f₄ origin u K ∧
      AlignedBank origin width u rows ∧ FlaggedScanBank L.finalScan w width source sink depth
        (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false rows :=
  layer_final_prepare_on L G d (raw G.round.survey.scan.base.walk.stateFits d)
    source sink depth origin t ws bank hl hRows hr

private theorem matching_probe_iff {C v : ℕ} (L : CountingLayerLayout C)
    (e : Fin v→Fin v→Bool) (source sink : Fin v) (depth : ℕ) :
    (∃ g∈layer (adjacencyStep e) source depth,surveyProbeTest L.finalScan.mode e g sink=true) ↔
      sink∈layer (adjacencyStep e) source depth := by
  simp [CountingLayerLayout.finalScan,surveyProbeTest]

theorem layer_final_call_sound_on {C n m b w width N : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source sink : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : FlaggedScanBank L.finalScan w width source sink depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (B : AlignedBank origin width t ws)
    (v : Config (L.block 11).controls N) (as : List (Fin 2))
    (hE : FirstExit (L.block 11).source x (L.block 11).exit
      (blockAt (L.block 11).source origin t) as v)
    (hB : BoundedTrace (L.block 11).source x (origin+1+C*width)
      (blockAt (L.block 11).source origin t) as) :
    ∃ bit, ReturnedFramedBit L.finalScan origin width bit ws v ∧
      (bit=true ↔ sink∈layer (adjacencyStep (ordinalEdge d)) source depth) := by
  change FirstExit (returningFlaggedSurvey L.finalScan) _ (surveyReturnBlock L.finalScan).exit
    (blockAt (surveyReturnBlock L.finalScan).source origin t) as v at hE
  rw [survey_return_block_exit,survey_return_block_start] at hE
  obtain ⟨q,hFrame,hBit⟩ := flagged_actual_return_exact_on L.finalScan d x hx (L.finalGeometry G.round)
    source sink depth origin t ws bank B.leftMarker B.payload B.rightMarker v as hE hB
  exact ⟨q,hFrame,hBit.trans (matching_probe_iff L _ _ _ _)⟩

theorem layer_final_call_sound {C n m b w width : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source sink : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : FlaggedScanBank L.finalScan w width source sink depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (B : AlignedBank origin width t ws)
    (v : Config (L.block 11).controls (n*(m*w))) (as : List (Fin 2))
    (hE : FirstExit (L.block 11).source (raw G.round.survey.scan.base.walk.stateFits d) (L.block 11).exit
      (blockAt (L.block 11).source origin t) as v)
    (hB : BoundedTrace (L.block 11).source (raw G.round.survey.scan.base.walk.stateFits d) (origin+1+C*width)
      (blockAt (L.block 11).source origin t) as) :
    ∃ bit, ReturnedFramedBit L.finalScan origin width bit ws v ∧
      (bit=true ↔ sink∈layer (adjacencyStep (ordinalEdge d)) source depth) :=
  layer_final_call_sound_on L G d (raw G.round.survey.scan.base.walk.stateFits d) (raw_dense_prefix G.round.survey.scan.base.walk.stateFits d)
    source sink depth origin t ws bank B v as hE hB

theorem layer_final_call_complete_on {C n m b w width N : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source sink : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : FlaggedScanBank L.finalScan w width source sink depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (B : AlignedBank origin width t ws) (bit : Bool)
    (he : bit=true ↔ sink∈layer (adjacencyStep (ordinalEdge d)) source depth) :
    let cap := origin+1+C*width
    ∃ (u : ℕ→Symbol) (zs : List (Row C)) (debit : ℕ),
      Block.Report (L.block 11) x cap origin t 1 origin u debit ∧
      AlignedBank origin width u zs ∧
      value (column L.round.survey.flag zs)=(if bit then 1 else 0) ∧ SurveyKeeps L.finalScan ws zs := by
  obtain ⟨v,as,hE,hB,hOut⟩ := (flagged_framed_first_return_exact_count_on L.finalScan d x hx (L.finalGeometry G.round)
    source sink depth origin t ws bit bank B.leftMarker B.payload B.rightMarker).mpr
      (he.trans (matching_probe_iff L _ _ _ _).symm)
  obtain ⟨u,zs,rfl,hLen,hData,hL,hR,hBit,hKeep⟩ := hOut
  refine ⟨u,zs,as.length+1,⟨AcceptReturn.returnPC,as,?_,hB,?_,le_rfl⟩,⟨hLen,hData,hL,hR⟩,hBit,hKeep⟩
  · change FirstExit (returningFlaggedSurvey L.finalScan) _ (surveyReturnBlock L.finalScan).exit
      (blockAt (surveyReturnBlock L.finalScan).source origin t) as (alignedAt AcceptReturn.returnPC 0 origin u)
    rw [survey_return_block_exit,survey_return_block_start]
    exact hE
  · change (if AcceptReturn.exit AcceptReturn.returnPC then some (1 : Fin 2) else none)=some 1
    simp [AcceptReturn.exit,AcceptReturn.returnPC,rightPC]

theorem layer_final_call_complete {C n m b w width : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source sink : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : FlaggedScanBank L.finalScan w width source sink depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (B : AlignedBank origin width t ws) (bit : Bool)
    (he : bit=true ↔ sink∈layer (adjacencyStep (ordinalEdge d)) source depth) :
    let x := raw G.round.survey.scan.base.walk.stateFits d
    let cap := origin+1+C*width
    ∃ (u : ℕ→Symbol) (zs : List (Row C)) (debit : ℕ),
      Block.Report (L.block 11) x cap origin t 1 origin u debit ∧
      AlignedBank origin width u zs ∧
      value (column L.round.survey.flag zs)=(if bit then 1 else 0) ∧ SurveyKeeps L.finalScan ws zs :=
  layer_final_call_complete_on L G d (raw G.round.survey.scan.base.walk.stateFits d) (raw_dense_prefix G.round.survey.scan.base.walk.stateFits d)
    source sink depth origin t ws bank B bit he

end P13.Diagnostics.Indexed.PhysicalAdapter
