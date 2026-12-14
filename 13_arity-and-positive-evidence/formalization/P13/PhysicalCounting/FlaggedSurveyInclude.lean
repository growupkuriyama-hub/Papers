import P13.PhysicalCounting.FlaggedSurveyCountCalls

/-! The flagged driver's selected-ordinal entry. Actual valid returns
preserve target and old flag, and require a genuine bounded walk. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph.Stream
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

private theorem seed_keeps_column {C : ℕ} (L : OrdinalSurveyLayout C) (ws : List (Row C))
    (k : Fin C) (h1 : k≠L.walk.current) (h2 : k≠L.walk.goal) (h3 : k≠L.walk.fuel) :
    column k (seedCopies L ws).2.2=column k ws := by
  unfold seedCopies
  rw [other_column .copy _ _ _ false _ h3,other_column .copy _ _ _ false _ h2,
    other_column .copy _ _ _ false _ h1]

theorem flagged_seed_post_framed_on {C n m b w width N : ℕ} (L : FlaggedSurveyLayout C)
    (x : Fin N→Bool) (geom : FlaggedScanGeometry L n m b w width)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source target g : WalkV n m b) (depth expected rem cnt : ℕ) (old : Bool)
    (bank : FlaggedScanBank L w width source target depth expected rem cnt old ws) (hg : g.val=rem)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Config (12*L.control+1) N→Prop) :
    let cap := origin+1+C*width
    ∃ u zs, FlaggedScanBank L w width source target depth expected rem cnt old zs ∧
      WalkBank L.scan.walk n m b w width (.count g source depth) zs ∧
      Rows u (origin+1) zs ∧ u origin=marker ∧ u cap=marker ∧ SurveyKeeps L ws zs ∧
      (FlaggedPost L x cap 2 origin t P ↔ FlaggedPost L x cap 5 origin u P) := by
  let cap := origin+1+C*width
  obtain ⟨t₁,t₂,u,f₁,f₂,f₃,hA,hB,hC,hData,hLeft,hRight⟩ :=
    survey_seed_reports L.scan x origin t ws hl hRows (by rwa [bank.scan.widthReady])
  rw [bank.scan.widthReady] at hA hB hC hRight
  have hPath (last : Config (12*L.control) N) :
      FlaggedPending L x cap last 2 origin t ↔ FlaggedPending L x cap last 5 origin u := by
    have h1 := flagged_pending_next_iff L x 2 3 origin cap _ t t₁ f₁ last hA (arithmetic_blind _ x) (fun _ => rfl)
    have h2 := flagged_pending_next_iff L x 3 4 origin cap _ t₁ t₂ f₂ last hB (arithmetic_blind _ x) (fun _ => rfl)
    have h3 := flagged_pending_next_iff L x 4 5 origin cap _ t₂ u f₃ last hC (arithmetic_blind _ x) (fun _ => rfl)
    exact h1.trans (h2.trans h3)
  obtain ⟨hB,hKeep⟩ := seed_copies_bank L.scan geom.scan.base ws g source depth bank.scan.widthReady
    bank.scan.fixed bank.scan.sourceReady (bank.scan.remainingReady.trans hg.symm) bank.scan.depthReady
  have extKeep (k : Fin C) (h : k∉L.scan.walk.mutables) (hg : k≠L.scan.walk.goal) :
      column k (seedCopies L.scan ws).2.2=column k ws := by
    exact seed_keeps_column L.scan ws k (fun he => h (by simp [OracleWalkLayout.mutables,he])) hg
      (fun he => h (by simp [OracleWalkLayout.mutables,he]))
  have hS := bank.scan.reframe hB.length hB.fixed hKeep
  have hT := (congrArg value (extKeep _ geom.targetSafe.2.1 geom.targetSafe.2.2)).trans bank.targetReady
  have hF := (congrArg value (extKeep _ geom.flagSafe.2.1 geom.flagSafe.2.2)).trans bank.flagReady
  exact ⟨u,_,⟨hS,hT,hF⟩,hB,hData,hLeft,hRight,SurveyKeeps.seed L ws,flagged_post_congr L x cap 2 5 origin t u P hPath⟩

theorem flagged_seed_post_framed {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : FlaggedScanGeometry L n m b w width)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source target g : WalkV n m b) (depth expected rem cnt : ℕ) (old : Bool)
    (bank : FlaggedScanBank L w width source target depth expected rem cnt old ws) (hg : g.val=rem)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Config (12*L.control+1) (n*(m*w))→Prop) :
    let x := raw geom.scan.base.walk.stateFits d
    let cap := origin+1+C*width
    ∃ u zs, FlaggedScanBank L w width source target depth expected rem cnt old zs ∧
      WalkBank L.scan.walk n m b w width (.count g source depth) zs ∧
      Rows u (origin+1) zs ∧ u origin=marker ∧ u cap=marker ∧ SurveyKeeps L ws zs ∧
      (FlaggedPost L x cap 2 origin t P ↔ FlaggedPost L x cap 5 origin u P) :=
  flagged_seed_post_framed_on L (raw geom.scan.base.walk.stateFits d) geom
    origin t ws source target g depth expected rem cnt old bank hg hl hRows hr P

theorem flagged_seed_post {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : FlaggedScanGeometry L n m b w width)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source target g : WalkV n m b) (depth expected rem cnt : ℕ) (old : Bool)
    (bank : FlaggedScanBank L w width source target depth expected rem cnt old ws) (hg : g.val=rem)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Config (12*L.control+1) (n*(m*w))→Prop) :
    let x := raw geom.scan.base.walk.stateFits d
    let cap := origin+1+C*width
    ∃ u zs, FlaggedScanBank L w width source target depth expected rem cnt old zs ∧
      WalkBank L.scan.walk n m b w width (.count g source depth) zs ∧
      Rows u (origin+1) zs ∧ u origin=marker ∧ u cap=marker ∧
      (FlaggedPost L x cap 2 origin t P ↔ FlaggedPost L x cap 5 origin u P) := by
  obtain ⟨u,zs,hBank,hWalk,hData,hLeft,hRight,_,h⟩ :=
    flagged_seed_post_framed L d geom origin t ws source target g depth expected rem cnt old bank hg hl hRows hr P
  exact ⟨u,zs,hBank,hWalk,hData,hLeft,hRight,h⟩

private theorem flagged_scan_reframe {C n m b w width : ℕ} {L : FlaggedSurveyLayout C}
    (geom : FlaggedScanGeometry L n m b w width) {source target : WalkV n m b}
    {depth expected rem cnt : ℕ} {old : Bool} {ws zs : List (Row C)}
    (bank : FlaggedScanBank L w width source target depth expected rem cnt old ws)
    (hN : zs.length=width) (hFixed : L.scan.walk.fixedBank n m b w zs)
    (hKeep : WalkKeeps L.scan.walk ws zs) :
    FlaggedScanBank L w width source target depth expected rem cnt old zs := by
  refine ⟨bank.scan.reframe hN hFixed (fun k hk => ?_),?_,?_⟩
  · exact hKeep k (geom.scan.base.callerSafe k hk).1 (geom.scan.base.callerSafe k hk).2.1
  · exact (congrArg value (hKeep _ geom.targetSafe.1 geom.targetSafe.2.1)).trans bank.targetReady
  · exact (congrArg value (hKeep _ geom.flagSafe.1 geom.flagSafe.2.1)).trans bank.flagReady

theorem flagged_walk_post_iff_framed_on {C n m b w width N : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (geom : FlaggedScanGeometry L n m b w width)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source target g : WalkV n m b) (depth expected rem cnt : ℕ) (old : Bool)
    (bank : FlaggedScanBank L w width source target depth expected rem cnt old ws)
    (hBank : WalkBank L.scan.walk n m b w width (.count g source depth) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Config (12*L.control+1) N→Prop) (Cond : Prop)
    (hNext : ∀ u zs, FlaggedScanBank L w width source target depth expected rem cnt old zs →
      WalkBank L.scan.walk n m b w width (.finish g g) zs → SurveyKeeps L ws zs →
      Rows u (origin+1) zs → u origin=marker → u (origin+1+C*width)=marker →
      (FlaggedPost L x (origin+1+C*width) 6 origin u P ↔ Cond)) :
    FlaggedPost L x (origin+1+C*width) 5 origin t P ↔
      Walk (adjacencyStep (ordinalEdge d)) g depth source ∧ Cond := by
  let cap := origin+1+C*width
  have hLocal (last : Config (12*L.control) N) :
      FlaggedPending L x cap last 5 origin t ↔
        ∃ (v : Config (L.block 5).controls N) (as : List (Fin 2)) (a : Fin 2),
          FirstExit (L.block 5).source x (L.block 5).exit (blockAt (L.block 5).source origin t) as v ∧
          BoundedTrace (L.block 5).source x cap (blockAt (L.block 5).source origin t) as ∧
          ContinuePending (flaggedSurveyDriver L) x cap last 5 (mapConfig (Fin.castLE (L.block_fits 5)) v)
            (resume (flaggedSurveyDriver L) x 5 (mapConfig (Fin.castLE (L.block_fits 5)) v) a) :=
    pending_block_after_first_exit L.block L.block_fits 0 5 (flaggedSurveyBranch L.mode) x cap (blockAt (L.block 5).source origin t) last (survey_walk_block_no_direct L.scan.walk x origin t)
  have hFlag : (L.block 5).returned AcceptReturn.returnPC=some 1 := by
    change (if AcceptReturn.exit AcceptReturn.returnPC then some (1 : Fin 2) else none)=some 1
    simp [AcceptReturn.exit,AcceptReturn.returnPC,rightPC]
  constructor
  · rintro ⟨last,hn,hP,hData⟩
    obtain ⟨r,as,a,hE,hB,hC⟩ := (hLocal last).mp hP
    obtain ⟨hW,u,zs,rfl,hFinish,hLeft,hRowsU,hRight,hKeep⟩ :=
      survey_walk_block_sound_on L.scan.walk origin geom.scan.base.walk d x hx g source depth t ws hBank hl hRows hr r as hE hB
    rw [show (origin : ℕ)=flaggedExitHead 5 origin by rfl,
      flagged_resume_report L 5 AcceptReturn.returnPC 1 a origin u x hFlag] at hC
    change FlaggedPending L x cap last 6 origin u at hC
    exact ⟨hW,(hNext u zs (flagged_scan_reframe geom bank hFinish.length hFinish.fixed hKeep)
      hFinish (.of_walk hKeep) hRowsU hLeft hRight).mp ⟨last,hn,hC,hData⟩⟩
  · rintro ⟨hWalk,hCond⟩
    obtain ⟨u,zs,⟨localPC,as,hE,hB,hRet,_⟩,hFinish,hLeft,hRowsU,hRight,hKeep⟩ :=
      survey_walk_block_report_on L.scan.walk origin geom.scan.base.walk d x hx g source depth t ws hBank hl hRows hr hWalk
    obtain ⟨last,hn,hP,hData⟩ := (hNext u zs (flagged_scan_reframe geom bank hFinish.length hFinish.fixed hKeep)
      hFinish (.of_walk hKeep) hRowsU hLeft hRight).mpr hCond
    refine ⟨last,hn,(hLocal last).mpr ⟨_,as,0,hE,hB,?_⟩,hData⟩
    change ContinuePending (flaggedSurveyDriver L) x cap last 5
      (mapConfig (Fin.castLE (L.block_fits 5)) (alignedAt localPC 0 (flaggedExitHead 5 origin) u))
      (resume (flaggedSurveyDriver L) x 5
        (mapConfig (Fin.castLE (L.block_fits 5)) (alignedAt localPC 0 (flaggedExitHead 5 origin) u)) 0)
    rw [flagged_resume_report L 5 localPC 1 0 origin u x hRet]
    exact hP

theorem flagged_walk_post_iff_framed {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : FlaggedScanGeometry L n m b w width)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source target g : WalkV n m b) (depth expected rem cnt : ℕ) (old : Bool)
    (bank : FlaggedScanBank L w width source target depth expected rem cnt old ws)
    (hBank : WalkBank L.scan.walk n m b w width (.count g source depth) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Config (12*L.control+1) (n*(m*w))→Prop) (Cond : Prop)
    (hNext : ∀ u zs, FlaggedScanBank L w width source target depth expected rem cnt old zs →
      WalkBank L.scan.walk n m b w width (.finish g g) zs → SurveyKeeps L ws zs →
      Rows u (origin+1) zs → u origin=marker → u (origin+1+C*width)=marker →
      (FlaggedPost L (raw geom.scan.base.walk.stateFits d) (origin+1+C*width) 6 origin u P ↔ Cond)) :
    FlaggedPost L (raw geom.scan.base.walk.stateFits d) (origin+1+C*width) 5 origin t P ↔
      Walk (adjacencyStep (ordinalEdge d)) g depth source ∧ Cond :=
  flagged_walk_post_iff_framed_on L d (raw geom.scan.base.walk.stateFits d) (raw_dense_prefix geom.scan.base.walk.stateFits d) geom
    origin t ws source target g depth expected rem cnt old bank hBank hl hRows hr P Cond hNext

theorem flagged_walk_post_iff {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : FlaggedScanGeometry L n m b w width)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source target g : WalkV n m b) (depth expected rem cnt : ℕ) (old : Bool)
    (bank : FlaggedScanBank L w width source target depth expected rem cnt old ws)
    (hBank : WalkBank L.scan.walk n m b w width (.count g source depth) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Config (12*L.control+1) (n*(m*w))→Prop) (Cond : Prop)
    (hNext : ∀ u zs, FlaggedScanBank L w width source target depth expected rem cnt old zs →
      WalkBank L.scan.walk n m b w width (.finish g g) zs →
      Rows u (origin+1) zs → u origin=marker → u (origin+1+C*width)=marker →
      (FlaggedPost L (raw geom.scan.base.walk.stateFits d) (origin+1+C*width) 6 origin u P ↔ Cond)) :
    FlaggedPost L (raw geom.scan.base.walk.stateFits d) (origin+1+C*width) 5 origin t P ↔
      Walk (adjacencyStep (ordinalEdge d)) g depth source ∧ Cond := by
  exact flagged_walk_post_iff_framed L d geom origin t ws source target g depth expected rem cnt old bank hBank
    hl hRows hr P Cond (fun u zs hBank' hFinish _ hd hLeft hRight => hNext u zs hBank' hFinish hd hLeft hRight)

end P13.Diagnostics.Indexed.PhysicalAdapter
