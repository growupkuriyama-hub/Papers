import P13.PhysicalCounting.CountingRoundBoundary

/-! Link round sites 2 through 6 at the actual dynamic boundary,
including arbitrary accepting paths of the nested survey. -/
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

theorem counting_round_constant_readonly {C n m b w width : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (kv : Fin C×ℕ)
    (h : kv∈L.survey.scan.walk.constants n m b w) :
    ReadOnlySurveyCol L.survey kv.1 := by
  have hw := geom.survey.scan.base.walk.constantsSafe kv h
  have hs := geom.survey.scan.reserved kv h
  exact ⟨hw.1,hw.2,geom.survey.scan.base.goalNotConstant kv h,hs.1,hs.2,geom.survey.constantsAside kv h⟩

theorem round_reset_pending_on {C n m b w width N : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hLen : ws.length=width) (hFixed : L.survey.scan.walk.fixedBank n m b w ws)
    (hs : value (column L.survey.scan.source ws)=source.val)
    (ht : value (column L.survey.target ws)=target.val)
    (hd : value (column L.survey.scan.depth ws)=depth)
    (he : value (column L.survey.scan.expected ws)=(layer (adjacencyStep (ordinalEdge d)) source depth).card)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let cap := origin+1+C*width
    ∃ u zs, FlaggedScanBank L.survey w width source target depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false zs ∧
      SurveyKeeps L.survey ws zs ∧ Rows u (origin+1) zs ∧ u origin=marker ∧ u cap=marker ∧
      ∀ last, RoundPending L x cap last 2 origin t ↔ RoundPending L x cap last 5 origin u := by
  obtain ⟨t₁,t₂,u,f₁,f₂,f₃,hA,hB,hC,hData,hL,hR⟩ :=
    round_reset_reports L x origin t ws hl hRows (by rwa [hLen])
  rw [hLen] at hA hB hC hR
  obtain ⟨hBank,hKeep⟩ := round_reset_bank L geom d source target depth ws hLen hFixed hs ht hd he
  refine ⟨u,_,hBank,hKeep,hData,hL,hR,fun last => ?_⟩
  have h1 := round_pending_next_iff L x 2 3 origin _ _ t t₁ f₁ last hA (arithmetic_blind _ x) rfl
  have h2 := round_pending_next_iff L x 3 4 origin _ _ t₁ t₂ f₂ last hB (arithmetic_blind _ x) rfl
  have h3 := round_pending_next_iff L x 4 5 origin _ _ t₂ u f₃ last hC (arithmetic_blind _ x) rfl
  exact h1.trans (h2.trans h3)

theorem round_reset_pending {C n m b w width : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hLen : ws.length=width) (hFixed : L.survey.scan.walk.fixedBank n m b w ws)
    (hs : value (column L.survey.scan.source ws)=source.val)
    (ht : value (column L.survey.target ws)=target.val)
    (hd : value (column L.survey.scan.depth ws)=depth)
    (he : value (column L.survey.scan.expected ws)=(layer (adjacencyStep (ordinalEdge d)) source depth).card)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let x := raw geom.survey.scan.base.walk.stateFits d
    let cap := origin+1+C*width
    ∃ u zs, FlaggedScanBank L.survey w width source target depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false zs ∧
      SurveyKeeps L.survey ws zs ∧ Rows u (origin+1) zs ∧ u origin=marker ∧ u cap=marker ∧
      ∀ last, RoundPending L x cap last 2 origin t ↔ RoundPending L x cap last 5 origin u :=
  round_reset_pending_on L geom d (raw geom.survey.scan.base.walk.stateFits d)
    source target depth origin t ws hLen hFixed hs ht hd he hl hRows hr

theorem round_survey_pending_iff_on {C n m b w width N : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : FlaggedScanBank L.survey w width source target depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (last : Config (8*L.control) N) (P : Bool→Prop)
    (hNext : ∀ bit u zs, Rows u (origin+1) zs → zs.length=width →
      u origin=marker → u (origin+1+C*width)=marker →
      value (column L.survey.flag zs)=(if bit then 1 else 0) → SurveyKeeps L.survey ws zs →
      (RoundPending L x (origin+1+C*width) last 6 origin u ↔ P bit)) :
    let e := ordinalEdge (b:=b) d
    RoundPending L x (origin+1+C*width) last 5 origin t ↔
      ∃ bit, (bit=true ↔ ∃ g∈layer (adjacencyStep e) source depth,stutteringEdge e g target=true) ∧ P bit := by
  let cap := origin+1+C*width
  have hNo (as : List (Fin 2)) (h : BeforeExit (L.block 5).source x (L.block 5).exit
      (blockAt (L.block 5).source origin t) as none) : False := by
    have hR := h.replay
    change read (TwoTrack.step (returningFlaggedSurvey L.survey) x)
      (blockAt (surveyReturnBlock L.survey).source origin t) as=none at hR
    have hNever (s : Config (12*L.survey.control+1) N) (hs : s≠none) :
        read (TwoTrack.step (returningFlaggedSurvey L.survey) x) s as≠none := by
      clear h hR
      induction as generalizing s with
      | nil => exact hs
      | cons a as ih => exact ih _ (returning_never_halts_directly _ x s a hs)
    exact hNever _ (by intro h; cases h) hR
  have hBlock := pending_block_after_first_exit L.block L.block_fits 0 5 countingRoundBranch x cap
    (blockAt (L.block 5).source origin t) last hNo
  have hFlag : (L.block 5).returned AcceptReturn.returnPC=some 1 := by
    change (if AcceptReturn.exit AcceptReturn.returnPC then some (1 : Fin 2) else none)=some 1
    simp [AcceptReturn.exit,AcceptReturn.returnPC,rightPC]
  constructor
  · intro h
    obtain ⟨v,as,a,hE,hB,hC⟩ := hBlock.mp h
    obtain ⟨bit,⟨u,zs,rfl,hN,hData,hL,hR,hVal,hKeep⟩,hBit⟩ :=
      round_survey_call_sound_on L geom d x hx source target depth origin t ws bank hl hRows hr v as hE hB
    change ContinuePending (countingRoundDriver L) x cap last 5 _
      (resume (countingRoundDriver L) x 5
        (mapConfig (Fin.castLE (L.block_fits 5)) (alignedAt AcceptReturn.returnPC 0 origin u)) a) at hC
    rw [round_resume_report L 5 AcceptReturn.returnPC 1 a origin u x hFlag] at hC
    exact ⟨bit,hBit,(hNext bit u zs hData hN hL hR hVal hKeep).mp hC⟩
  · rintro ⟨bit,hBit,hP⟩
    obtain ⟨u,_,_,⟨localPC,as,hE,hB,hF,_⟩,hFramed,_,_,_⟩ :=
      round_survey_call_complete_on L geom d x hx source target depth origin t ws bank hl hRows hr bit hBit
    obtain ⟨z,zs,hV,hN,hData,hL,hR,hVal,hKeep⟩ := hFramed
    have ht := congrArg bankTape hV
    change some u=some z at ht
    have htu := Option.some.inj ht
    subst z
    have hC := (hNext bit u zs hData hN hL hR hVal hKeep).mpr hP
    refine hBlock.mpr ⟨_,as,0,hE,hB,?_⟩
    change ContinuePending (countingRoundDriver L) x cap last 5 _
      (resume (countingRoundDriver L) x 5
        (mapConfig (Fin.castLE (L.block_fits 5)) (alignedAt localPC 0 origin u)) 0)
    rw [round_resume_report L 5 localPC 1 0 origin u x hF]
    exact hC

theorem round_survey_pending_iff {C n m b w width : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : FlaggedScanBank L.survey w width source target depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (last : Config (8*L.control) (n*(m*w))) (P : Bool→Prop)
    (hNext : ∀ bit u zs, Rows u (origin+1) zs → zs.length=width →
      u origin=marker → u (origin+1+C*width)=marker →
      value (column L.survey.flag zs)=(if bit then 1 else 0) → SurveyKeeps L.survey ws zs →
      (RoundPending L (raw geom.survey.scan.base.walk.stateFits d) (origin+1+C*width) last 6 origin u ↔ P bit)) :
    let e := ordinalEdge (b:=b) d
    RoundPending L (raw geom.survey.scan.base.walk.stateFits d) (origin+1+C*width) last 5 origin t ↔
      ∃ bit, (bit=true ↔ ∃ g∈layer (adjacencyStep e) source depth,stutteringEdge e g target=true) ∧ P bit :=
  round_survey_pending_iff_on L geom d (raw geom.survey.scan.base.walk.stateFits d) (raw_dense_prefix geom.survey.scan.base.walk.stateFits d)
    source target depth origin t ws bank hl hRows hr last P hNext

theorem round_selected_target_iff_on {C n m b w width N : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hLen : ws.length=width) (hFixed : L.survey.scan.walk.fixedBank n m b w ws)
    (hs : value (column L.survey.scan.source ws)=source.val)
    (ht : value (column L.survey.target ws)=target.val)
    (hd : value (column L.survey.scan.depth ws)=depth)
    (he : value (column L.survey.scan.expected ws)=(layer (adjacencyStep (ordinalEdge d)) source depth).card)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (last : Config (8*L.control) N) (P : Bool→Prop)
    (hNext : ∀ bit u zs, Rows u (origin+1) zs → zs.length=width →
      u origin=marker → u (origin+1+C*width)=marker →
      value (column L.survey.flag zs)=(if bit then 1 else 0) → SurveyKeeps L.survey ws zs →
      (RoundPending L x (origin+1+C*width) last 6 origin u ↔ P bit)) :
    let e := ordinalEdge (b:=b) d
    RoundPending L x (origin+1+C*width) last 2 origin t ↔
      ∃ bit, (bit=true ↔ ∃ g∈layer (adjacencyStep e) source depth,stutteringEdge e g target=true) ∧ P bit := by
  obtain ⟨u,zs,bank,hKeep,hData,hL,hR,h⟩ :=
    round_reset_pending_on L geom d x source target depth origin t ws hLen hFixed hs ht hd he hl hRows hr
  exact (h last).trans (round_survey_pending_iff_on L geom d x hx source target depth origin u zs bank hL hData hR
    last P (fun bit r rs hd hn hl hr hv hk => hNext bit r rs hd hn hl hr hv (hKeep.trans hk)))

theorem round_selected_target_iff {C n m b w width : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hLen : ws.length=width) (hFixed : L.survey.scan.walk.fixedBank n m b w ws)
    (hs : value (column L.survey.scan.source ws)=source.val)
    (ht : value (column L.survey.target ws)=target.val)
    (hd : value (column L.survey.scan.depth ws)=depth)
    (he : value (column L.survey.scan.expected ws)=(layer (adjacencyStep (ordinalEdge d)) source depth).card)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (last : Config (8*L.control) (n*(m*w))) (P : Bool→Prop)
    (hNext : ∀ bit u zs, Rows u (origin+1) zs → zs.length=width →
      u origin=marker → u (origin+1+C*width)=marker →
      value (column L.survey.flag zs)=(if bit then 1 else 0) → SurveyKeeps L.survey ws zs →
      (RoundPending L (raw geom.survey.scan.base.walk.stateFits d) (origin+1+C*width) last 6 origin u ↔ P bit)) :
    let e := ordinalEdge (b:=b) d
    RoundPending L (raw geom.survey.scan.base.walk.stateFits d) (origin+1+C*width) last 2 origin t ↔
      ∃ bit, (bit=true ↔ ∃ g∈layer (adjacencyStep e) source depth,stutteringEdge e g target=true) ∧ P bit :=
  round_selected_target_iff_on L geom d (raw geom.survey.scan.base.walk.stateFits d) (raw_dense_prefix geom.survey.scan.base.walk.stateFits d)
    source target depth origin t ws hLen hFixed hs ht hd he hl hRows hr last P hNext

end P13.Diagnostics.Indexed.PhysicalAdapter
