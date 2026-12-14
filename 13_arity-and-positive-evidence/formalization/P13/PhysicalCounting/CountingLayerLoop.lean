import P13.PhysicalCounting.CountingLayerBoundary

/-! Exact depth induction for the concrete prepared layer driver.
Both arbitrary successful low-level choices and existence of a
successful return are verified against the actual implicit graph. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

theorem layer_round_site_iff_on {C n m b w width N : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source sink : WalkV n m b) (depth fuel origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : LayerBank L w width d source sink depth fuel ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Prop)
    (hNext : ∀ u zs, RoundReturnBank L.round origin width ws u zs →
      value (column L.round.nextCount zs)=(layer (adjacencyStep (ordinalEdge d)) source (depth+1)).card →
      (LayerAccept L x (origin+1+C*width) 2 origin u ↔ P)) :
    LayerAccept L x (origin+1+C*width) 1 origin t ↔ P := by
  let cap := origin+1+C*width
  have hNo (as : List (Fin 2)) (h : BeforeExit (L.block 1).source x (L.block 1).exit
      (blockAt (L.block 1).source origin t) as none) : False :=
    returning_before_no_accept (CommandLoop.program (countingRoundDriver L.round)) x _
      (blockAt (L.block 1).source origin t) (by intro he; cases he) as h
  have hFlag : (L.block 1).returned AcceptReturn.returnPC=some 1 := by
    change (if AcceptReturn.exit AcceptReturn.returnPC then some (1 : Fin 2) else none)=some 1
    simp [AcceptReturn.exit,AcceptReturn.returnPC,rightPC]
  constructor
  · intro h
    obtain ⟨v,as,a,hE,hB,hC⟩ := (layer_accept_callback_iff L x 1 origin cap t hNo).mp h
    obtain ⟨u,zs,rfl,hOut,hCount⟩ := layer_round_call_sound_on L G d x hx source sink depth fuel origin t ws
      bank hl hRows hr v as hE hB
    rw [layer_resume_report L 1 AcceptReturn.returnPC 1 a origin u x hFlag] at hC
    exact (hNext u zs hOut hCount).mp hC
  · intro h
    obtain ⟨u,zs,debit,hRep,hOut,hCount⟩ := layer_round_call_complete_on L G d x hx source sink depth fuel origin t ws
      bank hl hRows hr
    exact layer_callback_report_continue L x 1 origin cap debit t u 1 hRep ((hNext u zs hOut hCount).mpr h)

theorem layer_round_site_iff {C n m b w width : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source sink : WalkV n m b) (depth fuel origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : LayerBank L w width d source sink depth fuel ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Prop)
    (hNext : ∀ u zs, RoundReturnBank L.round origin width ws u zs →
      value (column L.round.nextCount zs)=(layer (adjacencyStep (ordinalEdge d)) source (depth+1)).card →
      (LayerAccept L (raw G.round.survey.scan.base.walk.stateFits d) (origin+1+C*width) 2 origin u ↔ P)) :
    LayerAccept L (raw G.round.survey.scan.base.walk.stateFits d) (origin+1+C*width) 1 origin t ↔ P :=
  layer_round_site_iff_on L G d (raw G.round.survey.scan.base.walk.stateFits d) (raw_dense_prefix G.round.survey.scan.base.walk.stateFits d)
    source sink depth fuel origin t ws bank hl hRows hr P hNext

private theorem layer_final_flag_iff {C n width : ℕ} (L : CountingLayerLayout C)
    (x : Fin n→Bool) (origin : ℕ) (u : ℕ→Symbol) (zs : List (Row C)) (bit : Bool)
    (B : AlignedBank origin width u zs)
    (hZ : value (column L.round.survey.scan.walk.edge.zero zs)=0)
    (hBit : value (column L.round.survey.flag zs)=(if bit then 1 else 0)) :
    LayerAccept L x (origin+1+C*width) 12 origin u ↔ bit=false := by
  have hR := compare_report L.round.survey.scan.walk.edge.zero L.round.survey.flag x origin u zs
    B.leftMarker B.payload (by rw [B.rowsLength]; exact B.rightMarker) le_rfl
  rw [B.rowsLength,hZ,hBit] at hR
  cases bit with
  | false =>
    apply (layer_accept_site_iff L x 12 origin _ u u 0 _ hR (compare_block_blind _ _ x)).trans
    simp [layerReportedResult,countingLayerDecision,ContinueCall]
  | true =>
    apply (layer_accept_site_iff L x 12 origin _ u u 1 _ hR (compare_block_blind _ _ x)).trans
    simp [layerReportedResult,countingLayerDecision,ContinueCall]

theorem layer_final_site_iff_on {C n m b w width N : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source sink : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : FlaggedScanBank L.finalScan w width source sink depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (B : AlignedBank origin width t ws) :
    LayerAccept L x (origin+1+C*width) 11 origin t ↔
      sink∉layer (adjacencyStep (ordinalEdge d)) source depth := by
  let cap := origin+1+C*width
  let z := L.round.survey.scan.walk.edge.zero
  have hZC : (z,0)∈L.round.survey.scan.walk.constants n m b w := by simp [z,OracleWalkLayout.constants]
  have hZRead : ReadOnlySurveyCol L.finalScan z := counting_round_constant_readonly L.round G.round _ hZC
  have hZero := bank.scan.fixed _ hZC
  have hNo (as : List (Fin 2)) (h : BeforeExit (L.block 11).source x (L.block 11).exit
      (blockAt (L.block 11).source origin t) as none) : False :=
    returning_before_no_accept (CommandLoop.program (flaggedSurveyDriver L.finalScan)) x _
      (blockAt (L.block 11).source origin t) (by intro he; cases he) as h
  have hFlag : (L.block 11).returned AcceptReturn.returnPC=some 1 := by
    change (if AcceptReturn.exit AcceptReturn.returnPC then some (1 : Fin 2) else none)=some 1
    simp [AcceptReturn.exit,AcceptReturn.returnPC,rightPC]
  constructor
  · intro h
    obtain ⟨v,as,a,hE,hB,hC⟩ := (layer_accept_callback_iff L x 11 origin cap t hNo).mp h
    obtain ⟨bit,⟨u,zs,rfl,hLen,hRows,hL,hR,hBit,hKeep⟩,hExact⟩ :=
      layer_final_call_sound_on L G d x hx source sink depth origin t ws bank B v as hE hB
    rw [layer_resume_report L 11 AcceptReturn.returnPC 1 a origin u x hFlag] at hC
    have hzOut : value (column z zs)=0 := by rw [hKeep _ hZRead]; exact hZero
    have hFalse := (layer_final_flag_iff L x origin u zs bit ⟨hLen,hRows,hL,hR⟩ hzOut hBit).mp hC
    intro hh
    have ht := hExact.mpr hh
    rw [hFalse] at ht
    cases ht
  · intro hn
    have hExact : false=true ↔ sink∈layer (adjacencyStep (ordinalEdge d)) source depth :=
      by simp [hn]
    obtain ⟨u,zs,debit,hRep,B',hBit,hKeep⟩ :=
      layer_final_call_complete_on L G d x hx source sink depth origin t ws bank B false hExact
    have hzOut : value (column z zs)=0 := by rw [hKeep _ hZRead]; exact hZero
    exact layer_callback_report_continue L x 11 origin cap debit t u 1 hRep
      ((layer_final_flag_iff L x origin u zs false B' hzOut hBit).mpr rfl)

theorem layer_final_site_iff {C n m b w width : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source sink : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : FlaggedScanBank L.finalScan w width source sink depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (B : AlignedBank origin width t ws) :
    LayerAccept L (raw G.round.survey.scan.base.walk.stateFits d) (origin+1+C*width) 11 origin t ↔
      sink∉layer (adjacencyStep (ordinalEdge d)) source depth :=
  layer_final_site_iff_on L G d (raw G.round.survey.scan.base.walk.stateFits d) (raw_dense_prefix G.round.survey.scan.base.walk.stateFits d)
    source sink depth origin t ws bank B

theorem layer_final_prepared_iff_on {C n m b w width N : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source sink : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : LayerBank L w width d source sink depth 0 ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    LayerAccept L x (origin+1+C*width) 7 origin t ↔
      sink∉layer (adjacencyStep (ordinalEdge d)) source depth := by
  let cap := origin+1+C*width
  obtain ⟨t₁,t₂,t₃,u,zs,f₁,f₂,f₃,f₄,h₁,h₂,h₃,h₄,B,hBank⟩ :=
    layer_final_prepare_on L G d x source sink depth origin t ws bank hl hRows hr
  have h17 := layer_accept_next_iff L x 7 8 origin cap _ t t₁ f₁ h₁ (arithmetic_blind _ x) rfl
  have h28 := layer_accept_next_iff L x 8 9 origin cap _ t₁ t₂ f₂ h₂ (arithmetic_blind _ x) rfl
  have h39 := layer_accept_next_iff L x 9 10 origin cap _ t₂ t₃ f₃ h₃ (arithmetic_blind _ x) rfl
  have h410 := layer_accept_next_iff L x 10 11 origin cap _ t₃ u f₄ h₄ (arithmetic_blind _ x) rfl
  exact h17.trans (h28.trans (h39.trans (h410.trans (layer_final_site_iff_on L G d x hx source sink depth origin u zs hBank B))))

theorem layer_final_prepared_iff {C n m b w width : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source sink : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : LayerBank L w width d source sink depth 0 ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    LayerAccept L (raw G.round.survey.scan.base.walk.stateFits d) (origin+1+C*width) 7 origin t ↔
      sink∉layer (adjacencyStep (ordinalEdge d)) source depth :=
  layer_final_prepared_iff_on L G d (raw G.round.survey.scan.base.walk.stateFits d) (raw_dense_prefix G.round.survey.scan.base.walk.stateFits d)
    source sink depth origin t ws bank hl hRows hr

theorem physical_counting_layer_on {C n m b w width N : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source sink : WalkV n m b) (depth fuel origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : LayerBank L w width d source sink depth fuel ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    LayerAccept L x (origin+1+C*width) 0 origin t ↔
      sink∉layer (adjacencyStep (ordinalEdge d)) source (depth+fuel) := by
  let cap := origin+1+C*width
  let z := L.round.survey.scan.walk.edge.zero
  have hZ : (z,0)∈L.round.survey.scan.walk.constants n m b w := by simp [z,OracleWalkLayout.constants]
  induction fuel generalizing depth t ws with
  | zero =>
    have hR := compare_report z L.fuel x origin t ws hl hRows (by rwa [bank.rowsLength]) le_rfl
    have hV := bank.fixed _ hZ
    rw [bank.rowsLength,hV,bank.fuelReady] at hR
    have h0 := layer_accept_next_iff L x 0 7 origin cap _ t t 0 hR (compare_block_blind _ _ x) rfl
    simpa only [Nat.add_zero] using h0.trans (layer_final_prepared_iff_on L G d x hx source sink depth origin t ws bank hl hRows hr)
  | succ fuel ih =>
    have hR := compare_report z L.fuel x origin t ws hl hRows (by rwa [bank.rowsLength]) le_rfl
    have hV := bank.fixed _ hZ
    rw [bank.rowsLength,hV,bank.fuelReady] at hR
    have h1 := layer_accept_next_iff L x 0 1 origin cap _ t t 1 hR (compare_block_blind _ _ x) rfl
    apply h1.trans
    apply layer_round_site_iff_on L G d x hx source sink depth (fuel+1) origin t ws bank hl hRows hr
    intro u zs hOut hCount
    obtain ⟨t₁,t₂,t₃,t₄,v,vs,f₁,f₄,f₅,hA,hB,hC,hD,hE,B,newBank⟩ :=
      layer_advance_reports_on L G d x source sink depth fuel origin u ws zs bank hOut hCount
    have h23 := layer_accept_next_iff L x 2 3 origin cap _ u t₁ f₁ hA (arithmetic_blind _ _ ) rfl
    have h34 := layer_accept_next_iff L x 3 4 origin cap _ t₁ t₂ 0 hB (arithmetic_blind _ _) rfl
    have h45 := layer_accept_next_iff L x 4 5 origin cap _ t₂ t₃ 0 hC (arithmetic_blind _ _) rfl
    have h56 := layer_accept_next_iff L x 5 6 origin cap _ t₃ t₄ f₄ hD (arithmetic_blind _ _) rfl
    have h60 := layer_accept_next_iff L x 6 0 origin cap _ t₄ v f₅ hE (arithmetic_blind _ _) rfl
    have hEnd := ih (depth+1) v vs newBank B.leftMarker B.payload B.rightMarker
    rw [show depth+1+fuel=depth+(fuel+1) by omega] at hEnd
    exact h23.trans (h34.trans (h45.trans (h56.trans (h60.trans hEnd))))

theorem physical_counting_layer {C n m b w width : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source sink : WalkV n m b) (depth fuel origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : LayerBank L w width d source sink depth fuel ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    LayerAccept L (raw G.round.survey.scan.base.walk.stateFits d) (origin+1+C*width) 0 origin t ↔
      sink∉layer (adjacencyStep (ordinalEdge d)) source (depth+fuel) :=
  physical_counting_layer_on L G d (raw G.round.survey.scan.base.walk.stateFits d) (raw_dense_prefix G.round.survey.scan.base.walk.stateFits d)
    source sink depth fuel origin t ws bank hl hRows hr

theorem compiled_prepared_layer_on {C n m b w width N : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source sink : WalkV n m b) (depth fuel origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : LayerBank L w width d source sink depth fuel ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let cap := origin+1+C*width
    let D := countingLayerDriver L
    let M := compile (program D)
    let S := encode (mapConfig (pc (0 : Fin 13)) (countingLayerAt L 0 origin t))
    (∃ as, Within M x (2*cap+1) S as ∧ read (unboundedStep M x) S as=none) ↔
      sink∉layer (adjacencyStep (ordinalEdge d)) source (depth+fuel) := by
  dsimp only
  exact (compiled_driver_iff (k:=origin+1+C*width) (countingLayerDriver L)
    x 0 (countingLayerAt L 0 origin t)).trans
    (physical_counting_layer_on L G d x hx source sink depth fuel origin t ws bank hl hRows hr)

theorem compiled_prepared_layer {C n m b w width : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source sink : WalkV n m b) (depth fuel origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : LayerBank L w width d source sink depth fuel ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let x := raw G.round.survey.scan.base.walk.stateFits d
    let cap := origin+1+C*width
    let D := countingLayerDriver L
    let M := compile (program D)
    let S := encode (mapConfig (pc (0 : Fin 13)) (countingLayerAt L 0 origin t))
    (∃ as, Within M x (2*cap+1) S as ∧ read (unboundedStep M x) S as=none) ↔
      sink∉layer (adjacencyStep (ordinalEdge d)) source (depth+fuel) :=
  compiled_prepared_layer_on L G d (raw G.round.survey.scan.base.walk.stateFits d) (raw_dense_prefix G.round.survey.scan.base.walk.stateFits d)
    source sink depth fuel origin t ws bank hl hRows hr

theorem compiled_prepared_automaton_test_on {C n m w width N : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m (n^2-1) w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (hn : 0<n) (hm : 0<m) (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : LayerBank L w width d (firstIndex n m (n^2-1)) (lastIndex n m (n^2-1))
      0 (vertexWidth n m (n^2-1)-1) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let M := compile (program (countingLayerDriver L))
    let S := encode (mapConfig (pc (0 : Fin 13)) (countingLayerAt L 0 origin t))
    (∃ as, Within M x (2*(origin+1+C*width)+1) S as ∧ read (unboundedStep M x) S as=none) ↔
      TableCondition d := by
  dsimp only
  let b := n^2-1
  let s := firstIndex n m b
  let z := lastIndex n m b
  let e := ordinalEdge (b:=b) d
  have hV : 0<vertexWidth n m b := Nat.zero_lt_of_lt s.isLt
  have hReach : Reach (adjacencyStep e) s z ↔ Walk (adjacencyStep e) z (vertexWidth n m b-1) s := by
    rw [reach_iff_short,walk_spec,Fintype.card_fin]
    simp only [Nat.le_sub_one_iff_lt hV, Nat.succ_le_iff]
  refine (compiled_prepared_layer_on L G d x hx s z 0 (vertexWidth n m b-1) origin t ws bank hl hRows hr).trans ?_
  rw [Nat.zero_add,mem_layer,←hReach,adjacency_reach]
  exact (table_to_dag d hn hm).2.symm

theorem compiled_prepared_automaton_test {C n m w width : ℕ} (L : CountingLayerLayout C)
    (G : CountingLayerGeometry L n m (n^2-1) w width) (d : Fin n→Fin m→Fin n)
    (hn : 0<n) (hm : 0<m) (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : LayerBank L w width d (firstIndex n m (n^2-1)) (lastIndex n m (n^2-1))
      0 (vertexWidth n m (n^2-1)-1) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let x := raw G.round.survey.scan.base.walk.stateFits d
    let M := compile (program (countingLayerDriver L))
    let S := encode (mapConfig (pc (0 : Fin 13)) (countingLayerAt L 0 origin t))
    (∃ as, Within M x (2*(origin+1+C*width)+1) S as ∧ read (unboundedStep M x) S as=none) ↔
      TableCondition d :=
  compiled_prepared_automaton_test_on L G d (raw G.round.survey.scan.base.walk.stateFits d) (raw_dense_prefix G.round.survey.scan.base.walk.stateFits d)
    hn hm origin t ws bank hl hRows hr

end P13.Diagnostics.Indexed.PhysicalAdapter
