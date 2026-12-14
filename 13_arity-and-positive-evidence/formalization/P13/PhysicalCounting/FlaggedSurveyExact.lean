import P13.PhysicalCounting.FlaggedSurveyInclude

/-! Exact output bit of the complete flagged ordinal scan. The
indexed Survey counts distinct reached ordinals, and the actual
callback reports the accumulated Boolean of precisely those passed. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.FixedTyping.LabelledGraph.Stream.Machine
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker)
open TwoTrack.CommandLoop

theorem full_flagged_scan_post {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : FlaggedScanGeometry L n m b w width)
    (source target : WalkV n m b) (depth expected rem cnt origin : ℕ) (t : ℕ→Symbol)
    (ws : List (Row C)) (old requested : Bool)
    (bank : FlaggedScanBank L w width source target depth expected rem cnt old ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let e := ordinalEdge (b:=b) d
    let test := fun g => surveyProbeTest L.mode e g target
    FlaggedPost L (raw geom.scan.base.walk.stateFits d) (origin+1+C*width) 0 origin t
        (ReturnedSurveyBit L origin width requested) ↔
      ∃ gained hit, Survey (adjacencyStep e) source depth test
        (down (ordinalVertex source) rem) gained hit ∧ cnt+gained=expected ∧ requested=(old||hit) := by
  let x := raw geom.scan.base.walk.stateFits d
  let cap := origin+1+C*width
  let edge := adjacencyStep (ordinalEdge (b:=b) d)
  let test := fun g => surveyProbeTest L.mode (ordinalEdge (b:=b) d) g target
  let P := ReturnedSurveyBit (n:=n*(m*w)) L origin width requested
  let V (r c : ℕ) (old : Bool) := ∃ gained hit, Survey edge source depth test
    (down (ordinalVertex source) r) gained hit ∧ c+gained=expected ∧ requested=(old||hit)
  change FlaggedPost L x cap 0 origin t P ↔ V rem cnt old
  induction rem generalizing cnt t ws old with
  | zero =>
    have h0 := flagged_count_guard L d geom origin t ws source target depth expected 0 cnt old bank hl hRows hr P
    have h11 := flagged_scan_base L x origin t ws source target depth expected cnt old requested bank hRows hl hr
    have h : FlaggedPost L x cap 0 origin t P ↔ cnt=expected ∧ requested=old := h0.trans h11
    rw [h]
    constructor
    · rintro ⟨he,hbit⟩
      exact ⟨0,false,.done,by simpa using he,by simpa using hbit⟩
    · rintro ⟨g,h,hSurvey,hCnt,hFlag⟩
      change Survey edge source depth test [] g h at hSurvey
      cases hSurvey
      exact ⟨by simpa using hCnt,by simpa using hFlag⟩
  | succ rem ih =>
    have hN := bank.scan.cap
    have hLt : rem<vertexWidth n m b := by omega
    let g : WalkV n m b := ⟨rem,hLt⟩
    have hList : down (ordinalVertex source) (rem+1)=g::down (ordinalVertex source) rem := by
      simp [down,ordinalVertex,g,hLt]
    have hGuard := flagged_count_guard L d geom origin t ws source target depth expected (rem+1) cnt old
      bank hl hRows hr P
    have h01 : FlaggedPost L x cap 0 origin t P ↔ FlaggedPost L x cap 1 origin t P := by
      simpa using hGuard
    obtain ⟨u,us,bankU,hDataU,hLeftU,hRightU,hDec⟩ :=
      flagged_count_decrement L d geom origin t ws source target depth expected rem cnt old bank hl hRows hr P
    have hSkip : FlaggedPost L x cap 0 origin u P ↔ V rem cnt old :=
      ih cnt u us old bankU hLeftU hDataU hRightU
    obtain ⟨v,vs,bankV,hWalkBank,hDataV,hLeftV,hRightV,hSeed⟩ :=
      flagged_seed_post L d geom origin u us source target g depth expected rem cnt old bankU rfl hLeftU hDataU hRightU P
    have hNext (r : ℕ→Symbol) (rs : List (Row C))
        (bankR : FlaggedScanBank L w width source target depth expected rem cnt old rs)
        (hReached : WalkBank L.scan.walk n m b w width (.finish g g) rs)
        (hDataR : Rows r (origin+1) rs) (hLeftR : r origin=marker) (hRightR : r cap=marker) :
        FlaggedPost L x cap 6 origin r P ↔ V rem (cnt+1) (old||test g) := by
      obtain ⟨z,zs,hDataZ,hLenZ,hLeftZ,hRightZ,hFlagZ,hKeepZ,hHit⟩ :=
        flagged_pending_hit_transfer_uniform L geom.scan.base.walk d g target origin r rs old hReached
          bankR.targetReady bankR.flagReady ⟨geom.flagSafe.1,geom.flagSafe.2.1⟩ hLeftR hDataR hRightR
      have bankZ := bankR.after_hit geom hLenZ hFlagZ hKeepZ
      obtain ⟨y,ys,bankY,hDataY,hLeftY,hRightY,hInc⟩ :=
        flagged_count_increment L d geom origin z zs source target depth expected rem cnt (old||test g) bankZ
          (by omega) hLeftZ hDataZ hRightZ P
      exact (flagged_post_congr L x cap 6 10 origin r z P hHit).trans
        (hInc.trans (ih (cnt+1) y ys (old||test g) bankY hLeftY hDataY hRightY))
    have hInclude : FlaggedPost L x cap 2 origin u P ↔ Walk edge g depth source ∧ V rem (cnt+1) (old||test g) :=
      hSeed.trans (flagged_walk_post_iff L d geom origin v vs source target g depth expected rem cnt old
        bankV hWalkBank hLeftV hDataV hRightV P _ hNext)
    rw [h01,hDec,hSkip,hInclude]
    change (V rem cnt old ∨ (Walk edge g depth source ∧ V rem (cnt+1) (old||test g))) ↔
      ∃ gained hit, Survey edge source depth test
        (down (ordinalVertex source) (rem+1)) gained hit ∧ cnt+gained=expected ∧ requested=(old||hit)
    rw [hList]
    constructor
    · rintro (⟨gained,hit,hSur,hTotal,hFlag⟩ | ⟨hWalk,gained,hit,hSur,hTotal,hFlag⟩)
      · exact ⟨gained,hit,.skip hSur,hTotal,hFlag⟩
      · refine ⟨gained+1,test g||hit,.count hWalk hSur,by omega,?_⟩
        simpa only [Bool.or_assoc] using hFlag
    · rintro ⟨gained,hit,hSur,hTotal,hFlag⟩
      cases hSur with
      | skip hTail => exact .inl ⟨_,_,hTail,hTotal,hFlag⟩
      | count hWalk hTail =>
        exact .inr ⟨hWalk,_,_,hTail,by omega,by simpa only [Bool.or_assoc] using hFlag⟩

/-- Once the previous layer's exact cardinality has been supplied,
the returned bit is forced to equal the existential test on that layer. -/
theorem flagged_scan_at_exact_count {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : FlaggedScanGeometry L n m b w width)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (requested : Bool)
    (bank : FlaggedScanBank L w width source target depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let e := ordinalEdge (b:=b) d
    let layerSet := layer (adjacencyStep e) source depth
    FlaggedPost L (raw geom.scan.base.walk.stateFits d) (origin+1+C*width) 0 origin t
        (ReturnedSurveyBit L origin width requested) ↔
      (requested=true ↔ ∃ g∈layerSet,surveyProbeTest L.mode e g target=true) := by
  let e := ordinalEdge (b:=b) d
  let K := layer (adjacencyStep e) source depth
  let check := fun g => surveyProbeTest L.mode e g target
  dsimp only
  have hScan := full_flagged_scan_post L d geom source target depth K.card (vertexWidth n m b) 0 origin t ws
    false requested bank hl hRows hr
  dsimp only at hScan
  rw [hScan]
  constructor
  · rintro ⟨gained,bit,hSurvey,hSize,hBit⟩
    rw [Nat.zero_add] at hSize
    subst gained
    have he : requested=bit := by simpa using hBit
    rw [he]
    exact hSurvey.flag_exact (ordinal_nodup source)
  · intro hReq
    obtain ⟨bit,hSurvey⟩ := Survey.at_exact_count (adjacencyStep e) source depth check
      (down (ordinalVertex source) (vertexWidth n m b)) (ordinal_nodup source) (ordinal_mem source)
    have hBit : requested=bit := Bool.eq_iff_iff.mpr (hReq.trans (hSurvey.flag_exact (ordinal_nodup source)).symm)
    exact ⟨K.card,bit,hSurvey,by simp,by simpa using hBit⟩

theorem flagged_first_return_exact_count {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : FlaggedScanGeometry L n m b w width)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (requested : Bool)
    (bank : FlaggedScanBank L w width source target depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let e := ordinalEdge (b:=b) d
    let x := raw geom.scan.base.walk.stateFits d
    let layerSet := layer (adjacencyStep e) source depth
    let start := mapConfig leftPC (mapConfig (pc (0 : Fin 12)) (flaggedSurveyAt L 0 origin t))
    (∃ v as, FirstExit (returningFlaggedSurvey L) x AcceptReturn.exit start as v ∧
      BoundedTrace (returningFlaggedSurvey L) x (origin+1+C*width) start as ∧
      ReturnedSurveyBit L origin width requested v) ↔
      (requested=true ↔ ∃ g∈layerSet,surveyProbeTest L.mode e g target=true) := by
  dsimp only
  exact (flagged_post_is_first_return L (raw geom.scan.base.walk.stateFits d) (origin+1+C*width)
    0 origin t (ReturnedSurveyBit L origin width requested)).symm.trans
    (flagged_scan_at_exact_count L d geom source target depth origin t ws requested bank hl hRows hr)

end P13.Diagnostics.Indexed.PhysicalAdapter
