import P13.PhysicalCounting.CountingRoundTally

/-! Lift the round’s nested subcall to an observed returned configuration. -/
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

theorem round_survey_post_iff_on {C n m b w width N : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : FlaggedScanBank L.survey w width source target depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (Post : Config (8*L.control+1) N→Prop) (P : Bool→Prop)
    (hNext : ∀ bit u zs, Rows u (origin+1) zs → zs.length=width →
      u origin=marker → u (origin+1+C*width)=marker →
      value (column L.survey.flag zs)=(if bit then 1 else 0) → SurveyKeeps L.survey ws zs →
      (RoundPost L x (origin+1+C*width) 6 origin u Post ↔ P bit)) :
    let e := ordinalEdge (b:=b) d
    RoundPost L x (origin+1+C*width) 5 origin t Post ↔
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
  have hBlock (last : Config (8*L.control) N) := pending_block_after_first_exit L.block L.block_fits 0 5 countingRoundBranch x cap
    (blockAt (L.block 5).source origin t) last hNo
  have hFlag : (L.block 5).returned AcceptReturn.returnPC=some 1 := by
    change (if AcceptReturn.exit AcceptReturn.returnPC then some (1 : Fin 2) else none)=some 1
    simp [AcceptReturn.exit,AcceptReturn.returnPC,rightPC]
  constructor
  · rintro ⟨last,hn,h,hPost⟩
    obtain ⟨v,as,a,hE,hB,hC⟩ := (hBlock last).mp h
    obtain ⟨bit,⟨u,zs,rfl,hN,hData,hL,hR,hVal,hKeep⟩,hBit⟩ :=
      round_survey_call_sound_on L geom d x hx source target depth origin t ws bank hl hRows hr v as hE hB
    change ContinuePending (countingRoundDriver L) x cap last 5 _
      (resume (countingRoundDriver L) x 5
        (mapConfig (Fin.castLE (L.block_fits 5)) (alignedAt AcceptReturn.returnPC 0 origin u)) a) at hC
    rw [round_resume_report L 5 AcceptReturn.returnPC 1 a origin u x hFlag] at hC
    exact ⟨bit,hBit,(hNext bit u zs hData hN hL hR hVal hKeep).mp ⟨last,hn,hC,hPost⟩⟩
  · rintro ⟨bit,hBit,hP⟩
    obtain ⟨u,_,_,⟨localPC,as,hE,hB,hF,_⟩,hFramed,_,_,_⟩ :=
      round_survey_call_complete_on L geom d x hx source target depth origin t ws bank hl hRows hr bit hBit
    obtain ⟨z,zs,hV,hN,hData,hL,hR,hVal,hKeep⟩ := hFramed
    have ht := congrArg bankTape hV
    change some u=some z at ht
    have htu := Option.some.inj ht
    subst z
    obtain ⟨last,hn,hC,hPost⟩ := (hNext bit u zs hData hN hL hR hVal hKeep).mpr hP
    refine ⟨last,hn,(hBlock last).mpr ⟨_,as,0,hE,hB,?_⟩,hPost⟩
    change ContinuePending (countingRoundDriver L) x cap last 5 _
      (resume (countingRoundDriver L) x 5
        (mapConfig (Fin.castLE (L.block_fits 5)) (alignedAt localPC 0 origin u)) 0)
    rw [round_resume_report L 5 localPC 1 0 origin u x hF]
    exact hC

theorem round_survey_post_iff {C n m b w width : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : FlaggedScanBank L.survey w width source target depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (Post : Config (8*L.control+1) (n*(m*w))→Prop) (P : Bool→Prop)
    (hNext : ∀ bit u zs, Rows u (origin+1) zs → zs.length=width →
      u origin=marker → u (origin+1+C*width)=marker →
      value (column L.survey.flag zs)=(if bit then 1 else 0) → SurveyKeeps L.survey ws zs →
      (RoundPost L (raw geom.survey.scan.base.walk.stateFits d) (origin+1+C*width) 6 origin u Post ↔ P bit)) :
    let e := ordinalEdge (b:=b) d
    RoundPost L (raw geom.survey.scan.base.walk.stateFits d) (origin+1+C*width) 5 origin t Post ↔
      ∃ bit, (bit=true ↔ ∃ g∈layer (adjacencyStep e) source depth,stutteringEdge e g target=true) ∧ P bit :=
  round_survey_post_iff_on L geom d (raw geom.survey.scan.base.walk.stateFits d) (raw_dense_prefix geom.survey.scan.base.walk.stateFits d)
    source target depth origin t ws bank hl hRows hr Post P hNext

theorem round_post_congr {C n : ℕ} (L : CountingRoundLayout C) (x : Fin n→Bool)
    (cap : ℕ) (p q : Fin 8) (b : ℕ) (t u : ℕ→Symbol) (P : Config (8*L.control+1) n→Prop)
    (h : ∀ last, RoundPending L x cap last p b t ↔ RoundPending L x cap last q b u) :
    RoundPost L x cap p b t P ↔ RoundPost L x cap q b u P := by
  unfold RoundPost
  simp only [h]

theorem round_selected_target_post_iff_on {C n m b w width N : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hLen : ws.length=width) (hFixed : L.survey.scan.walk.fixedBank n m b w ws)
    (hs : value (column L.survey.scan.source ws)=source.val)
    (ht : value (column L.survey.target ws)=target.val)
    (hd : value (column L.survey.scan.depth ws)=depth)
    (he : value (column L.survey.scan.expected ws)=(layer (adjacencyStep (ordinalEdge d)) source depth).card)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (Post : Config (8*L.control+1) N→Prop) (P : Bool→Prop)
    (hNext : ∀ bit u zs, Rows u (origin+1) zs → zs.length=width →
      u origin=marker → u (origin+1+C*width)=marker →
      value (column L.survey.flag zs)=(if bit then 1 else 0) → SurveyKeeps L.survey ws zs →
      (RoundPost L x (origin+1+C*width) 6 origin u Post ↔ P bit)) :
    let e := ordinalEdge (b:=b) d
    RoundPost L x (origin+1+C*width) 2 origin t Post ↔
      ∃ bit, (bit=true ↔ ∃ g∈layer (adjacencyStep e) source depth,stutteringEdge e g target=true) ∧ P bit := by
  obtain ⟨u,zs,bank,hKeep,hData,hL,hR,h⟩ :=
    round_reset_pending_on L geom d x source target depth origin t ws hLen hFixed hs ht hd he hl hRows hr
  exact (round_post_congr L x (origin+1+C*width) 2 5 origin t u Post h).trans
    (round_survey_post_iff_on L geom d x hx source target depth origin u zs bank hL hData hR Post P (fun bit r rs hd hn hl hr hv hk => hNext bit r rs hd hn hl hr hv (hKeep.trans hk)))

theorem round_selected_target_post_iff {C n m b w width : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hLen : ws.length=width) (hFixed : L.survey.scan.walk.fixedBank n m b w ws)
    (hs : value (column L.survey.scan.source ws)=source.val)
    (ht : value (column L.survey.target ws)=target.val)
    (hd : value (column L.survey.scan.depth ws)=depth)
    (he : value (column L.survey.scan.expected ws)=(layer (adjacencyStep (ordinalEdge d)) source depth).card)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (Post : Config (8*L.control+1) (n*(m*w))→Prop) (P : Bool→Prop)
    (hNext : ∀ bit u zs, Rows u (origin+1) zs → zs.length=width →
      u origin=marker → u (origin+1+C*width)=marker →
      value (column L.survey.flag zs)=(if bit then 1 else 0) → SurveyKeeps L.survey ws zs →
      (RoundPost L (raw geom.survey.scan.base.walk.stateFits d) (origin+1+C*width) 6 origin u Post ↔ P bit)) :
    let e := ordinalEdge (b:=b) d
    RoundPost L (raw geom.survey.scan.base.walk.stateFits d) (origin+1+C*width) 2 origin t Post ↔
      ∃ bit, (bit=true ↔ ∃ g∈layer (adjacencyStep e) source depth,stutteringEdge e g target=true) ∧ P bit :=
  round_selected_target_post_iff_on L geom d (raw geom.survey.scan.base.walk.stateFits d) (raw_dense_prefix geom.survey.scan.base.walk.stateFits d)
    source target depth origin t ws hLen hFixed hs ht hd he hl hRows hr Post P hNext

end P13.Diagnostics.Indexed.PhysicalAdapter
