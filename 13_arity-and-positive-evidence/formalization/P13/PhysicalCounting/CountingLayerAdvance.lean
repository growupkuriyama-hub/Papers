import P13.PhysicalCounting.CountingLayerBank

/-! Five real arithmetic calls install the certified new layer
cardinality, advance the depth, consume one unit of fuel, then
reset the next-round cursor and accumulator. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph.Stream
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

structure AlignedBank {C : ℕ} (origin width : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) : Prop where
  rowsLength : ws.length=width
  payload : Rows t (origin+1) ws
  leftMarker : t origin=marker
  rightMarker : t (origin+1+C*width)=marker

theorem aligned_copy {C n : ℕ} (a d : Fin C) (x : Fin n→Bool) (origin width : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (B : AlignedBank origin width t ws) :
    ∃ f u zs, Block.Report (arithmeticBlock ⟨.copy,a,d,false⟩) x (origin+1+C*width) origin t f origin u
        (4*(C*width)+3) ∧
      AlignedBank origin width u zs ∧ column d zs=column a ws ∧
      ∀ k,k≠d→column k zs=column k ws := by
  obtain ⟨u,hE,hRows,hL,hR⟩ := arithmetic_bank_report ⟨.copy,a,d,false⟩ x origin t ws
    B.leftMarker B.payload (by rw [B.rowsLength]; exact B.rightMarker)
  rw [B.rowsLength] at hE hR
  exact ⟨_,u,_,hE,⟨(eval_length ..).trans B.rowsLength,hRows,hL,hR⟩,copy_destination ..,
    fun k hk => other_column .copy a d k false ws hk⟩

private theorem aligned_increase {C n : ℕ} (a d : Fin C) (x : Fin n→Bool) (origin width : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (B : AlignedBank origin width t ws)
    (hZ : value (column a ws)=0) (hFit : value (column d ws)+1<2^width) :
    ∃ u zs, Block.Report (arithmeticBlock (increaseCommand a d)) x (origin+1+C*width) origin t
        0 origin u (4*(C*width)+3) ∧
      AlignedBank origin width u zs ∧ value (column d zs)=value (column d ws)+1 ∧
      ∀ k,k≠d→column k zs=column k ws := by
  obtain ⟨u,zs,hRep,hRows,hLen,hValue,hKeep,hL,hR⟩ := survey_increment_report a d x origin t ws hZ
    (by rwa [B.rowsLength]) B.leftMarker B.payload (by rw [B.rowsLength]; exact B.rightMarker)
  rw [B.rowsLength] at hRep hLen hR
  exact ⟨u,zs,hRep,⟨hLen,hRows,hL,hR⟩,hValue,hKeep⟩

private theorem aligned_decrease {C n : ℕ} (a d : Fin C) (x : Fin n→Bool) (origin width : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (B : AlignedBank origin width t ws)
    (hZ : value (column a ws)=0) (hPos : 0<value (column d ws)) :
    ∃ u zs, Block.Report (arithmeticBlock (decreaseCommand a d)) x (origin+1+C*width) origin t
        0 origin u (4*(C*width)+3) ∧
      AlignedBank origin width u zs ∧ value (column d zs)+1=value (column d ws) ∧
      ∀ k,k≠d→column k zs=column k ws := by
  obtain ⟨u,zs,hRep,hRows,hLen,hValue,hKeep,hL,hR⟩ := survey_decrement_report a d x origin t ws hZ hPos
    B.leftMarker B.payload (by rw [B.rowsLength]; exact B.rightMarker)
  rw [B.rowsLength] at hRep hLen hR
  exact ⟨u,zs,hRep,⟨hLen,hRows,hL,hR⟩,hValue,hKeep⟩

private theorem layer_write_distinct {C n m b w width : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) :
    let S := L.round.survey.scan
    S.expected≠S.depth ∧ S.expected≠L.fuel ∧ S.expected≠L.round.survey.target ∧
    S.expected≠L.round.nextCount ∧ S.depth≠L.fuel ∧ S.depth≠L.round.survey.target ∧
    S.depth≠L.round.nextCount ∧ L.fuel≠L.round.survey.target ∧ L.fuel≠L.round.nextCount ∧
    L.round.survey.target≠L.round.nextCount := by
  dsimp only
  have nd := G.distinctWrites
  simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,List.not_mem_nil,not_false_eq_true,not_or,List.nodup_nil,and_true] at nd
  exact ⟨nd.2.1.1,Ne.symm nd.1.1,nd.2.1.2.1,nd.2.1.2.2,Ne.symm nd.1.2.1,
    nd.2.2.1.1,nd.2.2.1.2,nd.1.2.2.1,nd.1.2.2.2,nd.2.2.2⟩

theorem layer_advance_reports_on {C n m b w width N : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool)
    (source sink : WalkV n m b) (depth fuel origin : ℕ) (u : ℕ→Symbol)
    (ws zs : List (Row C)) (bank : LayerBank L w width d source sink depth (fuel+1) ws)
    (post : RoundReturnBank L.round origin width ws u zs)
    (hNext : value (column L.round.nextCount zs)=(layer (adjacencyStep (ordinalEdge d)) source (depth+1)).card) :
    let cap := origin+1+C*width
    let K := 4*(C*width)+3
    ∃ u₁ u₂ u₃ u₄ u₅ rows f₁ f₄ f₅,
      Block.Report (L.block 2) x cap origin u f₁ origin u₁ K ∧
      Block.Report (L.block 3) x cap origin u₁ 0 origin u₂ K ∧
      Block.Report (L.block 4) x cap origin u₂ 0 origin u₃ K ∧
      Block.Report (L.block 5) x cap origin u₃ f₄ origin u₄ K ∧
      Block.Report (L.block 6) x cap origin u₄ f₅ origin u₅ K ∧
      AlignedBank origin width u₅ rows ∧ LayerBank L w width d source sink (depth+1) fuel rows := by
  let R := L.round
  let S := R.survey.scan
  let z := S.walk.edge.zero
  let B : AlignedBank origin width u zs := ⟨post.rowsLength,post.payload,post.leftMarker,post.rightMarker⟩
  obtain ⟨hed,hef,het,hec,hdf,hdt,hdc,hft,hfc,htc⟩ := layer_write_distinct L G
  have hFixed := S.walk.fixed_transport n m b w ws zs bank.fixed
    (fun kv hk => post.keeps kv.1 (layer_round_frame_constant L G kv hk))
  have hzP : (z,0)∈S.walk.constants n m b w := by simp [z,S,R,OracleWalkLayout.constants]
  have hvP : (S.walk.vertexCount,vertexWidth n m b)∈S.walk.constants n m b w := by
    simp [S,R,OracleWalkLayout.constants]
  have hz := hFixed _ hzP
  have hZKeep := G.constantsOther _ hzP
  have hVKeep := G.constantsOther _ hvP
  have avoid (k : Fin C)
      (hk : k∉[L.fuel,L.round.survey.scan.expected,L.round.survey.scan.depth,
        L.round.survey.target,L.round.nextCount]) :
      k≠L.fuel ∧ k≠S.expected ∧ k≠S.depth ∧ k≠R.survey.target ∧ k≠R.nextCount := by
    simpa only [List.mem_cons,List.mem_singleton,List.not_mem_nil,not_false_eq_true,not_or,and_true] using hk
  obtain ⟨f₁,t₁,s₁,h₁,B₁,hV₁,e₁⟩ := aligned_copy R.nextCount S.expected x origin width u zs B
  have hz₁ : value (column z s₁)=0 := by rw [e₁ z (avoid z hZKeep).2.1]; exact hz
  have hd₁ : value (column S.depth s₁)=depth := by
    rw [e₁ S.depth (Ne.symm hed),post.keeps _ (layer_depth_readonly L G),bank.depthReady]
  have hFit : value (column S.depth s₁)+1<2^width := by
    rw [hd₁]
    have := bank.span
    have := G.round.survey.scan.base.capacity
    omega
  obtain ⟨t₂,s₂,h₂,B₂,hV₂,e₂⟩ := aligned_increase z S.depth x origin width t₁ s₁ B₁ hz₁ hFit
  have hz₂ : value (column z s₂)=0 := by rw [e₂ z (avoid z hZKeep).2.2.1,hz₁]
  have hf₂ : value (column L.fuel s₂)=fuel+1 := by
    rw [e₂ L.fuel (Ne.symm hdf),e₁ L.fuel (Ne.symm hef),post.keeps _ G.fuelKeeps,bank.fuelReady]
  obtain ⟨t₃,s₃,h₃,B₃,hV₃,e₃⟩ := aligned_decrease z L.fuel x origin width t₂ s₂ B₂ hz₂ (by omega)
  obtain ⟨f₄,t₄,s₄,h₄,B₄,hV₄,e₄⟩ := aligned_copy S.walk.vertexCount R.survey.target x origin width t₃ s₃ B₃
  obtain ⟨f₅,t₅,s₅,h₅,B₅,hV₅,e₅⟩ := aligned_copy z R.nextCount x origin width t₄ s₄ B₄
  have keep (k : Fin C)
      (hk : k∉[L.fuel,L.round.survey.scan.expected,L.round.survey.scan.depth,
        L.round.survey.target,L.round.nextCount]) : column k s₅=column k zs := by
    obtain ⟨a,b,c,d,e⟩ := avoid k hk
    rw [e₅ k e,e₄ k d,e₃ k a,e₂ k c,e₁ k b]
  refine ⟨t₁,t₂,t₃,t₄,t₅,s₅,f₁,f₄,f₅,h₁,h₂,h₃,h₄,h₅,B₅,?_⟩
  refine ⟨B₅.rowsLength,S.walk.fixed_transport n m b w zs s₅ hFixed
    (fun kv hk => keep _ (G.constantsOther kv hk)),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [keep S.source G.sourceOther,post.keeps _ (layer_source_readonly L G),bank.sourceReady]
  · rw [keep L.sink G.sinkOther,post.keeps _ G.sinkKeeps,bank.sinkReady]
  · rw [e₅ S.depth hdc,e₄ S.depth hdt,e₃ S.depth hdf,hV₂,hd₁]
  · rw [e₅ L.fuel hfc,e₄ L.fuel hft]
    omega
  · rw [e₅ S.expected hec,e₄ S.expected het,e₃ S.expected hef,e₂ S.expected hed,hV₁,hNext]
  · rw [e₅ R.survey.target htc,hV₄,e₃ _ (avoid _ hVKeep).1,e₂ _ (avoid _ hVKeep).2.2.1,
      e₁ _ (avoid _ hVKeep).2.1]
    exact hFixed _ hvP
  · rw [hV₅,e₄ z (avoid z hZKeep).2.2.2.1,e₃ z (avoid z hZKeep).1,hz₂]
  · have := bank.span
    omega

theorem layer_advance_reports {C n m b w width : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source sink : WalkV n m b) (depth fuel origin : ℕ) (u : ℕ→Symbol)
    (ws zs : List (Row C)) (bank : LayerBank L w width d source sink depth (fuel+1) ws)
    (post : RoundReturnBank L.round origin width ws u zs)
    (hNext : value (column L.round.nextCount zs)=(layer (adjacencyStep (ordinalEdge d)) source (depth+1)).card) :
    let x := raw G.round.survey.scan.base.walk.stateFits d
    let cap := origin+1+C*width
    let K := 4*(C*width)+3
    ∃ u₁ u₂ u₃ u₄ u₅ rows f₁ f₄ f₅,
      Block.Report (L.block 2) x cap origin u f₁ origin u₁ K ∧
      Block.Report (L.block 3) x cap origin u₁ 0 origin u₂ K ∧
      Block.Report (L.block 4) x cap origin u₂ 0 origin u₃ K ∧
      Block.Report (L.block 5) x cap origin u₃ f₄ origin u₄ K ∧
      Block.Report (L.block 6) x cap origin u₄ f₅ origin u₅ K ∧
      AlignedBank origin width u₅ rows ∧ LayerBank L w width d source sink (depth+1) fuel rows :=
  layer_advance_reports_on L G d (raw G.round.survey.scan.base.walk.stateFits d)
    source sink depth fuel origin u ws zs bank post hNext

end P13.Diagnostics.Indexed.PhysicalAdapter
