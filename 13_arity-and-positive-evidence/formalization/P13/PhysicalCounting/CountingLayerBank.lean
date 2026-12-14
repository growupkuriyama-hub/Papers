import P13.PhysicalCounting.CountingLayerControl

/-! Arithmetic invariant at entry to a prepared depth layer. The old
count equals the cardinality of the actual reachable layer; no
guess about the preceding computation is encoded in the controller. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph.Stream
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

structure LayerBank {C n m b : ℕ} (L : CountingLayerLayout C) (w width : ℕ)
    (d : Fin n→Fin m→Fin n) (source sink : WalkV n m b) (depth fuel : ℕ) (ws : List (Row C)) : Prop where
  rowsLength : ws.length=width
  fixed : L.round.survey.scan.walk.fixedBank n m b w ws
  sourceReady : value (column L.round.survey.scan.source ws)=source.val
  sinkReady : value (column L.sink ws)=sink.val
  depthReady : value (column L.round.survey.scan.depth ws)=depth
  fuelReady : value (column L.fuel ws)=fuel
  priorReady : value (column L.round.survey.scan.expected ws)=(layer (adjacencyStep (ordinalEdge d)) source depth).card
  targetReady : value (column L.round.survey.target ws)=vertexWidth n m b
  nextReady : value (column L.round.nextCount ws)=0
  span : depth+fuel<vertexWidth n m b

theorem layer_round_frame_constant {C n m b w width : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (kv : Fin C×ℕ)
    (h : kv∈L.round.survey.scan.walk.constants n m b w) :
    ReadOnlyRoundCol L.round kv.1 :=
  ⟨counting_round_constant_readonly L.round G.round kv h,
    G.round.targetNotConstant kv h,G.round.countNotConstant kv h⟩

theorem layer_source_readonly {C n m b w width : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) : ReadOnlyRoundCol L.round L.round.survey.scan.source :=
  ⟨G.round.sourceReadOnly,fun h => G.sourceOther (by simp [h]),
    fun h => G.sourceOther (by simp [h])⟩

theorem layer_depth_readonly {C n m b w width : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) : ReadOnlyRoundCol L.round L.round.survey.scan.depth := by
  have h := G.distinctWrites
  simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,List.not_mem_nil,not_false_eq_true,not_or, List.nodup_nil, and_true] at h
  exact ⟨G.round.depthReadOnly,h.2.2.1.1,h.2.2.1.2⟩

theorem layer_round_call_sound_on {C n m b w width N : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source sink : WalkV n m b) (depth fuel origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : LayerBank L w width d source sink depth fuel ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (v : Config (L.block 1).controls N) (as : List (Fin 2))
    (hE : FirstExit (L.block 1).source x (L.block 1).exit
      (blockAt (L.block 1).source origin t) as v)
    (hB : BoundedTrace (L.block 1).source x (origin+1+C*width)
      (blockAt (L.block 1).source origin t) as) :
    ∃ u zs, v=alignedAt AcceptReturn.returnPC 0 origin u ∧ RoundReturnBank L.round origin width ws u zs ∧
      value (column L.round.nextCount zs)=(layer (adjacencyStep (ordinalEdge d)) source (depth+1)).card := by
  change FirstExit (returningCountingRound L.round) _ (roundReturnBlock L.round).exit
    (blockAt (roundReturnBlock L.round).source origin t) as v at hE
  rw [round_return_block_exit,round_return_block_start] at hE
  exact physical_round_return_sound_on L.round G.round d x hx source depth origin t ws
    bank.rowsLength bank.fixed bank.sourceReady bank.depthReady bank.priorReady bank.targetReady bank.nextReady
    hl hRows hr v as hE hB

theorem layer_round_call_sound {C n m b w width : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source sink : WalkV n m b) (depth fuel origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : LayerBank L w width d source sink depth fuel ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (v : Config (L.block 1).controls (n*(m*w))) (as : List (Fin 2))
    (hE : FirstExit (L.block 1).source (raw G.round.survey.scan.base.walk.stateFits d) (L.block 1).exit
      (blockAt (L.block 1).source origin t) as v)
    (hB : BoundedTrace (L.block 1).source (raw G.round.survey.scan.base.walk.stateFits d) (origin+1+C*width)
      (blockAt (L.block 1).source origin t) as) :
    ∃ u zs, v=alignedAt AcceptReturn.returnPC 0 origin u ∧ RoundReturnBank L.round origin width ws u zs ∧
      value (column L.round.nextCount zs)=(layer (adjacencyStep (ordinalEdge d)) source (depth+1)).card :=
  layer_round_call_sound_on L G d (raw G.round.survey.scan.base.walk.stateFits d) (raw_dense_prefix G.round.survey.scan.base.walk.stateFits d)
    source sink depth fuel origin t ws bank hl hRows hr v as hE hB

theorem layer_round_call_complete_on {C n m b w width N : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source sink : WalkV n m b) (depth fuel origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : LayerBank L w width d source sink depth fuel ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let cap := origin+1+C*width
    ∃ u zs debit, Block.Report (L.block 1) x cap origin t 1 origin u debit ∧
      RoundReturnBank L.round origin width ws u zs ∧
      value (column L.round.nextCount zs)=(layer (adjacencyStep (ordinalEdge d)) source (depth+1)).card := by
  obtain ⟨u,zs,as,hE,hB,hBank,hV⟩ := physical_round_return_complete_on L.round G.round d x hx source depth origin t ws
    bank.rowsLength bank.fixed bank.sourceReady bank.depthReady bank.priorReady bank.targetReady bank.nextReady hl hRows hr
  refine ⟨u,zs,as.length+1,⟨AcceptReturn.returnPC,as,?_,hB,?_,le_rfl⟩,hBank,hV⟩
  · change FirstExit (returningCountingRound L.round) _ (roundReturnBlock L.round).exit
      (blockAt (roundReturnBlock L.round).source origin t) as (alignedAt AcceptReturn.returnPC 0 origin u)
    rw [round_return_block_exit,round_return_block_start]
    exact hE
  · change (if AcceptReturn.exit AcceptReturn.returnPC then some (1 : Fin 2) else none)=some 1
    simp [AcceptReturn.exit,AcceptReturn.returnPC,rightPC]

theorem layer_round_call_complete {C n m b w width : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source sink : WalkV n m b) (depth fuel origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : LayerBank L w width d source sink depth fuel ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let x := raw G.round.survey.scan.base.walk.stateFits d
    let cap := origin+1+C*width
    ∃ u zs debit, Block.Report (L.block 1) x cap origin t 1 origin u debit ∧
      RoundReturnBank L.round origin width ws u zs ∧
      value (column L.round.nextCount zs)=(layer (adjacencyStep (ordinalEdge d)) source (depth+1)).card :=
  layer_round_call_complete_on L G d (raw G.round.survey.scan.base.walk.stateFits d) (raw_dense_prefix G.round.survey.scan.base.walk.stateFits d)
    source sink depth fuel origin t ws bank hl hRows hr

end P13.Diagnostics.Indexed.PhysicalAdapter
