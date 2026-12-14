import P13.PhysicalCounting.CountingRoundControl

/-! The nested survey site of the real counting round returns the
true predecessor bit. The next-count register and the prior cardinality
are stable under every bounded successful subcall. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker)
open TwoTrack.CommandLoop

theorem round_survey_call_sound_on {C n m b w width N : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : FlaggedScanBank L.survey w width source target depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (v : Config (L.block 5).controls N) (as : List (Fin 2))
    (hE : FirstExit (L.block 5).source x (L.block 5).exit
      (blockAt (L.block 5).source origin t) as v)
    (hB : BoundedTrace (L.block 5).source x (origin+1+C*width)
      (blockAt (L.block 5).source origin t) as) :
    let e := ordinalEdge (b:=b) d
    ∃ bit, ReturnedFramedBit L.survey origin width bit ws v ∧
      (bit=true ↔ ∃ g∈layer (adjacencyStep e) source depth,stutteringEdge e g target=true) := by
  change FirstExit (returningFlaggedSurvey L.survey) x
    (surveyReturnBlock L.survey).exit (blockAt (surveyReturnBlock L.survey).source origin t) as v at hE
  rw [survey_return_block_exit,survey_return_block_start] at hE
  obtain ⟨bit,hF,hBit⟩ := flagged_actual_return_exact_on L.survey d x hx geom.survey source target depth origin t ws
    bank hl hRows hr v as hE hB
  exact ⟨bit,hF,by simpa only [geom.mode,surveyProbeTest] using hBit⟩

theorem round_survey_call_sound {C n m b w width : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : FlaggedScanBank L.survey w width source target depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (v : Config (L.block 5).controls (n*(m*w))) (as : List (Fin 2))
    (hE : FirstExit (L.block 5).source (raw geom.survey.scan.base.walk.stateFits d) (L.block 5).exit
      (blockAt (L.block 5).source origin t) as v)
    (hB : BoundedTrace (L.block 5).source (raw geom.survey.scan.base.walk.stateFits d) (origin+1+C*width)
      (blockAt (L.block 5).source origin t) as) :
    let e := ordinalEdge (b:=b) d
    ∃ bit, ReturnedFramedBit L.survey origin width bit ws v ∧
      (bit=true ↔ ∃ g∈layer (adjacencyStep e) source depth,stutteringEdge e g target=true) :=
  round_survey_call_sound_on L geom d (raw geom.survey.scan.base.walk.stateFits d) (raw_dense_prefix geom.survey.scan.base.walk.stateFits d)
    source target depth origin t ws bank hl hRows hr v as hE hB

theorem round_survey_call_complete_on {C n m b w width N : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : FlaggedScanBank L.survey w width source target depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (bit : Bool)
    (he : bit=true ↔ ∃ g∈layer (adjacencyStep (ordinalEdge d)) source depth,
      stutteringEdge (ordinalEdge d) g target=true) :
    let cap := origin+1+C*width
    ∃ (u : ℕ→Symbol) (zs : List (Row C)) (debit : ℕ),
      Block.Report (L.block 5) x cap origin t 1 origin u debit ∧
      ReturnedFramedBit (n:=N) L.survey origin width bit ws (alignedAt AcceptReturn.returnPC 0 origin u) ∧
      column L.nextCount zs=column L.nextCount ws ∧ Rows u (origin+1) zs ∧ zs.length=width := by
  have he' : bit=true ↔ ∃ g∈layer (adjacencyStep (ordinalEdge d)) source depth,
      surveyProbeTest L.survey.mode (ordinalEdge d) g target=true := by
    simpa only [geom.mode,surveyProbeTest] using he
  obtain ⟨v,as,hE,hB,hFrame⟩ :=
    (flagged_framed_first_return_exact_count_on L.survey d x hx geom.survey source target depth origin t ws bit
      bank hl hRows hr).mpr he'
  obtain ⟨u,zs,rfl,hN,hData,hL,hR,hBit,hKeep⟩ := hFrame
  refine ⟨u,zs,as.length+1,⟨AcceptReturn.returnPC,as,?_,hB,?_,le_rfl⟩,
    ⟨u,zs,rfl,hN,hData,hL,hR,hBit,hKeep⟩,hKeep _ geom.outerCount,hData,hN⟩
  · change FirstExit (returningFlaggedSurvey L.survey) _ (surveyReturnBlock L.survey).exit
      (blockAt (surveyReturnBlock L.survey).source origin t) as (alignedAt AcceptReturn.returnPC 0 origin u)
    rw [survey_return_block_exit,survey_return_block_start]
    exact hE
  · change (if AcceptReturn.exit AcceptReturn.returnPC then some (1 : Fin 2) else none)=some 1
    simp [AcceptReturn.exit,AcceptReturn.returnPC,rightPC]

theorem round_survey_call_complete {C n m b w width : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : FlaggedScanBank L.survey w width source target depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (bit : Bool)
    (he : bit=true ↔ ∃ g∈layer (adjacencyStep (ordinalEdge d)) source depth,
      stutteringEdge (ordinalEdge d) g target=true) :
    let x := raw geom.survey.scan.base.walk.stateFits d
    let cap := origin+1+C*width
    ∃ (u : ℕ→Symbol) (zs : List (Row C)) (debit : ℕ),
      Block.Report (L.block 5) x cap origin t 1 origin u debit ∧
      ReturnedFramedBit (n:=n*(m*w)) L.survey origin width bit ws (alignedAt AcceptReturn.returnPC 0 origin u) ∧
      column L.nextCount zs=column L.nextCount ws ∧ Rows u (origin+1) zs ∧ zs.length=width :=
  round_survey_call_complete_on L geom d (raw geom.survey.scan.base.walk.stateFits d) (raw_dense_prefix geom.survey.scan.base.walk.stateFits d)
    source target depth origin t ws bank hl hRows hr bit he

end P13.Diagnostics.Indexed.PhysicalAdapter
