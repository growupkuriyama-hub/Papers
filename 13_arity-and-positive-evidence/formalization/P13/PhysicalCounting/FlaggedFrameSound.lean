import P13.PhysicalCounting.FlaggedFramedSurvey

/-! Universal footprint soundness, not just a witness with the
desired frame. The postcondition may pin the exact returned tape,
so an outer caller cannot encounter an unframed successful return. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph.Stream
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker)
open TwoTrack.CommandLoop

theorem flagged_walk_post_sound_framed_on {C n m b w width N : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (geom : FlaggedScanGeometry L n m b w width)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source target g : WalkV n m b) (depth expected rem cnt : ℕ) (old : Bool)
    (bank : FlaggedScanBank L w width source target depth expected rem cnt old ws)
    (hBank : WalkBank L.scan.walk n m b w width (.count g source depth) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Config (12*L.control+1) N→Prop)
    (hPost : FlaggedPost L x (origin+1+C*width) 5 origin t P) :
    let cap := origin+1+C*width
    ∃ u zs, FlaggedScanBank L w width source target depth expected rem cnt old zs ∧
      WalkBank L.scan.walk n m b w width (.finish g g) zs ∧ SurveyKeeps L ws zs ∧
      Rows u (origin+1) zs ∧ u origin=marker ∧ u cap=marker ∧
      FlaggedPost L x cap 6 origin u P := by
  let cap := origin+1+C*width
  obtain ⟨last,hn,hP,hPost⟩ := hPost
  have hBlock := pending_block_after_first_exit L.block L.block_fits 0 5 (flaggedSurveyBranch L.mode) x cap
    (blockAt (L.block 5).source origin t) last (survey_walk_block_no_direct L.scan.walk x origin t)
  obtain ⟨r,as,a,hE,hB,hC⟩ := hBlock.mp hP
  obtain ⟨_,u,zs,rfl,hFinish,hLeft,hRowsU,hRight,hKeep⟩ :=
    survey_walk_block_sound_on L.scan.walk origin geom.scan.base.walk d x hx g source depth t ws hBank hl hRows hr r as hE hB
  have hFlag : (L.block 5).returned AcceptReturn.returnPC=some 1 := by
    change (if AcceptReturn.exit AcceptReturn.returnPC then some (1 : Fin 2) else none)=some 1
    simp [AcceptReturn.exit,AcceptReturn.returnPC,rightPC]
  change ContinuePending (flaggedSurveyDriver L) x cap last 5 _
    (resume (flaggedSurveyDriver L) x 5 (mapConfig (Fin.castLE (L.block_fits 5))
      (alignedAt AcceptReturn.returnPC 0 (flaggedExitHead 5 origin) u)) a) at hC
  rw [flagged_resume_report L 5 AcceptReturn.returnPC 1 a origin u x hFlag] at hC
  have hs := bank.scan.reframe hFinish.length hFinish.fixed
    (fun k hk => hKeep k (geom.scan.base.callerSafe k hk).1 (geom.scan.base.callerSafe k hk).2.1)
  have ht := (congrArg Counter.value (hKeep L.target geom.targetSafe.1 geom.targetSafe.2.1)).trans bank.targetReady
  have hf := (congrArg Counter.value (hKeep L.flag geom.flagSafe.1 geom.flagSafe.2.1)).trans bank.flagReady
  exact ⟨u,zs,⟨hs,ht,hf⟩,hFinish,.of_walk hKeep,hRowsU,hLeft,hRight,⟨last,hn,hC,hPost⟩⟩

theorem flagged_walk_post_sound_framed {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : FlaggedScanGeometry L n m b w width)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source target g : WalkV n m b) (depth expected rem cnt : ℕ) (old : Bool)
    (bank : FlaggedScanBank L w width source target depth expected rem cnt old ws)
    (hBank : WalkBank L.scan.walk n m b w width (.count g source depth) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Config (12*L.control+1) (n*(m*w))→Prop)
    (hPost : FlaggedPost L (raw geom.scan.base.walk.stateFits d) (origin+1+C*width) 5 origin t P) :
    let x := raw geom.scan.base.walk.stateFits d
    let cap := origin+1+C*width
    ∃ u zs, FlaggedScanBank L w width source target depth expected rem cnt old zs ∧
      WalkBank L.scan.walk n m b w width (.finish g g) zs ∧ SurveyKeeps L ws zs ∧
      Rows u (origin+1) zs ∧ u origin=marker ∧ u cap=marker ∧
      FlaggedPost L x cap 6 origin u P :=
  flagged_walk_post_sound_framed_on L d (raw geom.scan.base.walk.stateFits d) (raw_dense_prefix geom.scan.base.walk.stateFits d) geom
    origin t ws source target g depth expected rem cnt old bank hBank hl hRows hr P hPost

theorem flagged_scan_post_frame_sound_on {C n m b w width N : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (geom : FlaggedScanGeometry L n m b w width)
    (source target : WalkV n m b) (depth expected rem cnt origin : ℕ) (t : ℕ→Symbol)
    (ws base : List (Row C)) (old : Bool)
    (bank : FlaggedScanBank L w width source target depth expected rem cnt old ws)
    (hFrame : SurveyKeeps L base ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Config (12*L.control+1) N→Prop)
    (hReturn : FlaggedPost L x (origin+1+C*width) 0 origin t P) :
    ∃ (u : ℕ→Symbol) (zs : List (Row C)) (outBit : Bool),
      Rows u (origin+1) zs ∧ zs.length=width ∧ u origin=marker ∧
      u (origin+1+C*width)=marker ∧ SurveyKeeps L base zs ∧
      Counter.value (column L.flag zs)=(if outBit then 1 else 0) ∧ P (alignedAt AcceptReturn.returnPC 0 origin u) := by
  let cap := origin+1+C*width
  induction rem generalizing cnt t ws old with
  | zero =>
    have h0 := flagged_count_guard_on L x origin t ws source target depth expected 0 cnt old bank hl hRows hr P
    have h11 : FlaggedPost L x cap 11 origin t P := h0.mp hReturn
    have hx := flagged_final_return_iff L x origin t ws hl hRows (by rwa [bank.scan.widthReady]) P
    rw [bank.scan.widthReady] at hx
    exact ⟨t,ws,old,hRows,bank.scan.widthReady,hl,hr,hFrame,bank.flagReady,(hx.mp h11).2⟩
  | succ rem ih =>
    have hN := bank.scan.cap
    have hLt : rem<vertexWidth n m b := by omega
    let g : WalkV n m b := ⟨rem,hLt⟩
    have h0 := flagged_count_guard_on L x origin t ws source target depth expected (rem+1) cnt old bank hl hRows hr P
    have h1 : FlaggedPost L x cap 1 origin t P := by simpa using h0.mp hReturn
    obtain ⟨u,us,bankU,hDataU,hLeftU,hRightU,hKeepU,hDec⟩ :=
      flagged_count_decrement_framed_on L x geom origin t ws source target depth expected rem cnt old bank hl hRows hr P
    rcases hDec.mp h1 with h0 | h2
    · exact ih cnt u us old bankU (hFrame.trans hKeepU) hLeftU hDataU hRightU h0
    · obtain ⟨v,vs,bankV,hWalkBank,hDataV,hLeftV,hRightV,hKeepV,hSeed⟩ :=
        flagged_seed_post_framed_on L x geom origin u us source target g depth expected rem cnt old bankU rfl
          hLeftU hDataU hRightU P
      obtain ⟨r,rs,bankR,hReached,hKeepR,hDataR,hLeftR,hRightR,h6⟩ :=
        flagged_walk_post_sound_framed_on L d x hx geom origin v vs source target g depth expected rem cnt old bankV
          hWalkBank hLeftV hDataV hRightV P (hSeed.mp h2)
      let hit := surveyProbeTest L.mode (ordinalEdge (b:=b) d) g target
      obtain ⟨z,zs,hDataZ,hLenZ,hLeftZ,hRightZ,hFlagZ,hKeepZ,hHit⟩ :=
        flagged_pending_hit_transfer_uniform_on L geom.scan.base.walk d x hx g target origin r rs old hReached
          bankR.targetReady bankR.flagReady ⟨geom.flagSafe.1,geom.flagSafe.2.1⟩ hLeftR hDataR hRightR
      have bankZ := bankR.after_hit geom hLenZ hFlagZ hKeepZ
      obtain ⟨y,ys,bankY,hDataY,hLeftY,hRightY,hKeepY,hInc⟩ :=
        flagged_count_increment_framed_on L x geom origin z zs source target depth expected rem cnt (old||hit) bankZ
          (by omega) hLeftZ hDataZ hRightZ P
      exact ih (cnt+1) y ys (old||hit) bankY
        (((((hFrame.trans hKeepU).trans hKeepV).trans hKeepR).trans (.of_hit hKeepZ)).trans hKeepY)
        hLeftY hDataY hRightY (hInc.mp ((flagged_post_congr L x cap 6 10 origin r z P hHit).mp h6))

theorem flagged_scan_post_frame_sound {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : FlaggedScanGeometry L n m b w width)
    (source target : WalkV n m b) (depth expected rem cnt origin : ℕ) (t : ℕ→Symbol)
    (ws base : List (Row C)) (old : Bool)
    (bank : FlaggedScanBank L w width source target depth expected rem cnt old ws)
    (hFrame : SurveyKeeps L base ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Config (12*L.control+1) (n*(m*w))→Prop)
    (hReturn : FlaggedPost L (raw geom.scan.base.walk.stateFits d) (origin+1+C*width) 0 origin t P) :
    ∃ (u : ℕ→Symbol) (zs : List (Row C)) (outBit : Bool),
      Rows u (origin+1) zs ∧ zs.length=width ∧ u origin=marker ∧
      u (origin+1+C*width)=marker ∧ SurveyKeeps L base zs ∧
      Counter.value (column L.flag zs)=(if outBit then 1 else 0) ∧ P (alignedAt AcceptReturn.returnPC 0 origin u) :=
  flagged_scan_post_frame_sound_on L d (raw geom.scan.base.walk.stateFits d) (raw_dense_prefix geom.scan.base.walk.stateFits d) geom
    source target depth expected rem cnt origin t ws base old bank hFrame hl hRows hr P hReturn

theorem flagged_actual_return_framed_on {C n m b w width N : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (geom : FlaggedScanGeometry L n m b w width)
    (source target : WalkV n m b) (depth expected rem cnt origin : ℕ) (t : ℕ→Symbol)
    (ws : List (Row C)) (old : Bool)
    (bank : FlaggedScanBank L w width source target depth expected rem cnt old ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (v : Config (12*L.control+1) N) (as : List (Fin 2))
    (hE : FirstExit (returningFlaggedSurvey L) x AcceptReturn.exit
      (mapConfig leftPC (mapConfig (pc (0 : Fin 12)) (flaggedSurveyAt L 0 origin t))) as v)
    (hB : BoundedTrace (returningFlaggedSurvey L) x (origin+1+C*width)
      (mapConfig leftPC (mapConfig (pc (0 : Fin 12)) (flaggedSurveyAt L 0 origin t))) as) :
    ∃ bit, ReturnedFramedBit L origin width bit ws v := by
  have h := (flagged_post_is_first_return L x (origin+1+C*width)
    0 origin t (fun r => v=r)).mpr ⟨v,as,hE,hB,rfl⟩
  obtain ⟨u,zs,bit,hData,hN,hL,hR,hKeep,hFlag,hV⟩ :=
    flagged_scan_post_frame_sound_on L d x hx geom source target depth expected rem cnt origin t ws ws old
      bank (.refl L ws) hl hRows hr _ h
  exact ⟨bit,u,zs,hV,hN,hData,hL,hR,hFlag,hKeep⟩

theorem flagged_actual_return_framed {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : FlaggedScanGeometry L n m b w width)
    (source target : WalkV n m b) (depth expected rem cnt origin : ℕ) (t : ℕ→Symbol)
    (ws : List (Row C)) (old : Bool)
    (bank : FlaggedScanBank L w width source target depth expected rem cnt old ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (v : Config (12*L.control+1) (n*(m*w))) (as : List (Fin 2))
    (hE : FirstExit (returningFlaggedSurvey L) (raw geom.scan.base.walk.stateFits d) AcceptReturn.exit
      (mapConfig leftPC (mapConfig (pc (0 : Fin 12)) (flaggedSurveyAt L 0 origin t))) as v)
    (hB : BoundedTrace (returningFlaggedSurvey L) (raw geom.scan.base.walk.stateFits d) (origin+1+C*width)
      (mapConfig leftPC (mapConfig (pc (0 : Fin 12)) (flaggedSurveyAt L 0 origin t))) as) :
    ∃ bit, ReturnedFramedBit L origin width bit ws v :=
  flagged_actual_return_framed_on L d (raw geom.scan.base.walk.stateFits d) (raw_dense_prefix geom.scan.base.walk.stateFits d) geom
    source target depth expected rem cnt origin t ws old bank hl hRows hr v as hE hB

theorem flagged_actual_return_exact_on {C n m b w width N : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (geom : FlaggedScanGeometry L n m b w width)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : FlaggedScanBank L w width source target depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (v : Config (12*L.control+1) N) (as : List (Fin 2))
    (hE : FirstExit (returningFlaggedSurvey L) x AcceptReturn.exit
      (mapConfig leftPC (mapConfig (pc (0 : Fin 12)) (flaggedSurveyAt L 0 origin t))) as v)
    (hB : BoundedTrace (returningFlaggedSurvey L) x (origin+1+C*width)
      (mapConfig leftPC (mapConfig (pc (0 : Fin 12)) (flaggedSurveyAt L 0 origin t))) as) :
    let e := ordinalEdge (b:=b) d
    ∃ bit, ReturnedFramedBit L origin width bit ws v ∧
      (bit=true ↔ ∃ g∈layer (adjacencyStep e) source depth,surveyProbeTest L.mode e g target=true) := by
  obtain ⟨bit,hF⟩ := flagged_actual_return_framed_on L d x hx geom source target depth _ _ 0 origin t ws false bank
    hl hRows hr v as hE hB
  have hPost := (flagged_post_is_first_return L x (origin+1+C*width)
    0 origin t (ReturnedFramedBit L origin width bit ws)).mpr ⟨v,as,hE,hB,hF⟩
  exact ⟨bit,hF,(flagged_framed_scan_at_exact_count_on L d x hx geom source target depth origin t ws bit
    bank hl hRows hr).mp hPost⟩

theorem flagged_actual_return_exact {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : FlaggedScanGeometry L n m b w width)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : FlaggedScanBank L w width source target depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (v : Config (12*L.control+1) (n*(m*w))) (as : List (Fin 2))
    (hE : FirstExit (returningFlaggedSurvey L) (raw geom.scan.base.walk.stateFits d) AcceptReturn.exit
      (mapConfig leftPC (mapConfig (pc (0 : Fin 12)) (flaggedSurveyAt L 0 origin t))) as v)
    (hB : BoundedTrace (returningFlaggedSurvey L) (raw geom.scan.base.walk.stateFits d) (origin+1+C*width)
      (mapConfig leftPC (mapConfig (pc (0 : Fin 12)) (flaggedSurveyAt L 0 origin t))) as) :
    let e := ordinalEdge (b:=b) d
    ∃ bit, ReturnedFramedBit L origin width bit ws v ∧
      (bit=true ↔ ∃ g∈layer (adjacencyStep e) source depth,surveyProbeTest L.mode e g target=true) :=
  flagged_actual_return_exact_on L d (raw geom.scan.base.walk.stateFits d) (raw_dense_prefix geom.scan.base.walk.stateFits d) geom
    source target depth origin t ws bank hl hRows hr v as hE hB

end P13.Diagnostics.Indexed.PhysicalAdapter
