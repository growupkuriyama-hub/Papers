import P13.PhysicalCounting.FlaggedSurveyExact

/-! Frame the complete flagged survey on arbitrary caller-owned
columns, and read the exact Boolean from the actual returned tape. -/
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


def ReturnedFramedBit {C n : ℕ} (L : FlaggedSurveyLayout C)
    (origin width : ℕ) (bit : Bool) (base : List (Row C)) (cfg : Config (12*L.control+1) n) : Prop :=
  ∃ (t : ℕ→Symbol) (ws : List (Row C)),
    cfg=alignedAt AcceptReturn.returnPC 0 origin t ∧
    ws.length=width ∧ Rows t (origin+1) ws ∧ t origin=marker ∧ t (origin+1+C*width)=marker ∧
    TwoTrack.Counter.value (column L.flag ws)=(if bit then 1 else 0) ∧ SurveyKeeps L base ws

theorem at_return_framed_bit_iff {C n : ℕ} (L : FlaggedSurveyLayout C)
    (origin width : ℕ) (t : ℕ→Symbol) (ws base : List (Row C)) (actual requested : Bool)
    (hLen : ws.length=width) (hRows : Rows t (origin+1) ws) (hLeft : t origin=marker)
    (hRight : t (origin+1+C*width)=marker)
    (hBit : TwoTrack.Counter.value (column L.flag ws)=(if actual then 1 else 0)) :
    ReturnedFramedBit (n:=n) L origin width requested base (alignedAt AcceptReturn.returnPC 0 origin t) ↔
      requested=actual ∧ SurveyKeeps L base ws := by
  constructor
  · rintro ⟨u,zs,hU,hN,hData,hL,hR,hV,hKeep⟩
    have hT := congrArg bankTape hU
    change some t=some u at hT
    have hTu := Option.some.inj hT
    subst u
    have hx := (at_return_bit_iff (n:=n) L origin width t ws actual requested hLen hRows hLeft hRight hBit).mp
      ⟨t,zs,rfl,hN,hData,hL,hR,hV⟩
    have hs := same_rows hRows hData (hLen.trans hN.symm)
    exact ⟨hx,hs.symm ▸ hKeep⟩
  · rintro ⟨rfl,hKeep⟩
    exact ⟨t,ws,rfl,hLen,hRows,hLeft,hRight,hBit,hKeep⟩

theorem flagged_framed_base {C n m b w width N : ℕ} (L : FlaggedSurveyLayout C)
    (x : Fin N→Bool) (origin : ℕ) (t : ℕ→Symbol) (ws base : List (Row C))
    (source target : WalkV n m b) (depth expected count : ℕ) (old requested : Bool)
    (bank : FlaggedScanBank L w width source target depth expected 0 count old ws)
    (hKeep : SurveyKeeps L base ws)
    (hRows : Rows t (origin+1) ws) (hl : t origin=marker) (hr : t (origin+1+C*width)=marker) :
    FlaggedPost L x (origin+1+C*width) 11 origin t (ReturnedFramedBit L origin width requested base) ↔
      count=expected ∧ requested=old := by
  have hf := flagged_final_return_iff L x origin t ws hl hRows
    (by rwa [bank.scan.widthReady]) (ReturnedFramedBit L origin width requested base)
  rw [bank.scan.widthReady,bank.scan.countReady,bank.scan.expectedReady] at hf
  exact hf.trans (and_congr Iff.rfl ((at_return_framed_bit_iff L origin width t ws base old requested
    bank.scan.widthReady hRows hl hr bank.flagReady).trans (and_iff_left hKeep)))

theorem full_flagged_framed_scan_post_on {C n m b w width N : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (geom : FlaggedScanGeometry L n m b w width)
    (source target : WalkV n m b) (depth expected rem cnt origin : ℕ) (t : ℕ→Symbol)
    (ws base : List (Row C)) (old requested : Bool)
    (bank : FlaggedScanBank L w width source target depth expected rem cnt old ws)
    (hFrame : SurveyKeeps L base ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let e := ordinalEdge (b:=b) d
    let test := fun g => surveyProbeTest L.mode e g target
    FlaggedPost L x (origin+1+C*width) 0 origin t
        (ReturnedFramedBit L origin width requested base) ↔
      ∃ gained hit, Survey (adjacencyStep e) source depth test
        (down (ordinalVertex source) rem) gained hit ∧ cnt+gained=expected ∧ requested=(old||hit) := by
  let cap := origin+1+C*width
  let edge := adjacencyStep (ordinalEdge (b:=b) d)
  let test := fun g => surveyProbeTest L.mode (ordinalEdge (b:=b) d) g target
  let P := ReturnedFramedBit (n:=N) L origin width requested base
  let V (r c : ℕ) (old : Bool) := ∃ gained hit, Survey edge source depth test
    (down (ordinalVertex source) r) gained hit ∧ c+gained=expected ∧ requested=(old||hit)
  change FlaggedPost L x cap 0 origin t P ↔ V rem cnt old
  induction rem generalizing cnt t ws old with
  | zero =>
    have h0 := flagged_count_guard_on L x origin t ws source target depth expected 0 cnt old bank hl hRows hr P
    have h11 := flagged_framed_base L x origin t ws base source target depth expected cnt old requested bank hFrame hRows hl hr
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
    have hGuard := flagged_count_guard_on L x origin t ws source target depth expected (rem+1) cnt old
      bank hl hRows hr P
    have h01 : FlaggedPost L x cap 0 origin t P ↔ FlaggedPost L x cap 1 origin t P := by
      simpa using hGuard
    obtain ⟨u,us,bankU,hDataU,hLeftU,hRightU,hKeepU,hDec⟩ :=
      flagged_count_decrement_framed_on L x geom origin t ws source target depth expected rem cnt old bank hl hRows hr P
    have hSkip : FlaggedPost L x cap 0 origin u P ↔ V rem cnt old :=
      ih cnt u us old bankU (hFrame.trans hKeepU) hLeftU hDataU hRightU
    obtain ⟨v,vs,bankV,hWalkBank,hDataV,hLeftV,hRightV,hKeepV,hSeed⟩ :=
      flagged_seed_post_framed_on L x geom origin u us source target g depth expected rem cnt old bankU rfl hLeftU hDataU hRightU P
    have hNext (r : ℕ→Symbol) (rs : List (Row C))
        (bankR : FlaggedScanBank L w width source target depth expected rem cnt old rs)
        (hReached : WalkBank L.scan.walk n m b w width (.finish g g) rs) (hKeepR : SurveyKeeps L vs rs)
        (hDataR : Rows r (origin+1) rs) (hLeftR : r origin=marker) (hRightR : r cap=marker) :
        FlaggedPost L x cap 6 origin r P ↔ V rem (cnt+1) (old||test g) := by
      obtain ⟨z,zs,hDataZ,hLenZ,hLeftZ,hRightZ,hFlagZ,hKeepZ,hHit⟩ :=
        flagged_pending_hit_transfer_uniform_on L geom.scan.base.walk d x hx g target origin r rs old hReached
          bankR.targetReady bankR.flagReady ⟨geom.flagSafe.1,geom.flagSafe.2.1⟩ hLeftR hDataR hRightR
      have bankZ := bankR.after_hit geom hLenZ hFlagZ hKeepZ
      obtain ⟨y,ys,bankY,hDataY,hLeftY,hRightY,hKeepY,hInc⟩ :=
        flagged_count_increment_framed_on L x geom origin z zs source target depth expected rem cnt (old||test g) bankZ
          (by omega) hLeftZ hDataZ hRightZ P
      exact (flagged_post_congr L x cap 6 10 origin r z P hHit).trans
        (hInc.trans (ih (cnt+1) y ys (old||test g) bankY
          (((((hFrame.trans hKeepU).trans hKeepV).trans hKeepR).trans (.of_hit hKeepZ)).trans hKeepY)
          hLeftY hDataY hRightY))
    have hInclude : FlaggedPost L x cap 2 origin u P ↔ Walk edge g depth source ∧ V rem (cnt+1) (old||test g) :=
      hSeed.trans (flagged_walk_post_iff_framed_on L d x hx geom origin v vs source target g depth expected rem cnt old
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

theorem full_flagged_framed_scan_post {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : FlaggedScanGeometry L n m b w width)
    (source target : WalkV n m b) (depth expected rem cnt origin : ℕ) (t : ℕ→Symbol)
    (ws base : List (Row C)) (old requested : Bool)
    (bank : FlaggedScanBank L w width source target depth expected rem cnt old ws)
    (hFrame : SurveyKeeps L base ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let e := ordinalEdge (b:=b) d
    let test := fun g => surveyProbeTest L.mode e g target
    FlaggedPost L (raw geom.scan.base.walk.stateFits d) (origin+1+C*width) 0 origin t
        (ReturnedFramedBit L origin width requested base) ↔
      ∃ gained hit, Survey (adjacencyStep e) source depth test
        (down (ordinalVertex source) rem) gained hit ∧ cnt+gained=expected ∧ requested=(old||hit) :=
  full_flagged_framed_scan_post_on L d (raw geom.scan.base.walk.stateFits d) (raw_dense_prefix geom.scan.base.walk.stateFits d) geom
    source target depth expected rem cnt origin t ws base old requested bank hFrame hl hRows hr

/-- Once the previous layer's exact cardinality has been supplied,
the returned bit is forced to equal the existential test on that layer. -/
theorem flagged_framed_scan_at_exact_count_on {C n m b w width N : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (geom : FlaggedScanGeometry L n m b w width)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (requested : Bool)
    (bank : FlaggedScanBank L w width source target depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let e := ordinalEdge (b:=b) d
    let layerSet := layer (adjacencyStep e) source depth
    FlaggedPost L x (origin+1+C*width) 0 origin t
        (ReturnedFramedBit L origin width requested ws) ↔
      (requested=true ↔ ∃ g∈layerSet,surveyProbeTest L.mode e g target=true) := by
  let e := ordinalEdge (b:=b) d
  let K := layer (adjacencyStep e) source depth
  let check := fun g => surveyProbeTest L.mode e g target
  dsimp only
  have hScan := full_flagged_framed_scan_post_on L d x hx geom source target depth K.card (vertexWidth n m b) 0 origin t ws ws
    false requested bank (.refl L ws) hl hRows hr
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

theorem flagged_framed_scan_at_exact_count {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : FlaggedScanGeometry L n m b w width)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (requested : Bool)
    (bank : FlaggedScanBank L w width source target depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let e := ordinalEdge (b:=b) d
    let layerSet := layer (adjacencyStep e) source depth
    FlaggedPost L (raw geom.scan.base.walk.stateFits d) (origin+1+C*width) 0 origin t
        (ReturnedFramedBit L origin width requested ws) ↔
      (requested=true ↔ ∃ g∈layerSet,surveyProbeTest L.mode e g target=true) :=
  flagged_framed_scan_at_exact_count_on L d (raw geom.scan.base.walk.stateFits d) (raw_dense_prefix geom.scan.base.walk.stateFits d) geom
    source target depth origin t ws requested bank hl hRows hr

theorem flagged_framed_first_return_exact_count_on {C n m b w width N : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (geom : FlaggedScanGeometry L n m b w width)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (requested : Bool)
    (bank : FlaggedScanBank L w width source target depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let e := ordinalEdge (b:=b) d
    let layerSet := layer (adjacencyStep e) source depth
    let start := mapConfig leftPC (mapConfig (pc (0 : Fin 12)) (flaggedSurveyAt L 0 origin t))
    (∃ v as, FirstExit (returningFlaggedSurvey L) x AcceptReturn.exit start as v ∧
      BoundedTrace (returningFlaggedSurvey L) x (origin+1+C*width) start as ∧
      ReturnedFramedBit L origin width requested ws v) ↔
      (requested=true ↔ ∃ g∈layerSet,surveyProbeTest L.mode e g target=true) := by
  dsimp only
  exact (flagged_post_is_first_return L x (origin+1+C*width)
    0 origin t (ReturnedFramedBit L origin width requested ws)).symm.trans
    (flagged_framed_scan_at_exact_count_on L d x hx geom source target depth origin t ws requested bank hl hRows hr)

theorem flagged_framed_first_return_exact_count {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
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
      ReturnedFramedBit L origin width requested ws v) ↔
      (requested=true ↔ ∃ g∈layerSet,surveyProbeTest L.mode e g target=true) :=
  flagged_framed_first_return_exact_count_on L d (raw geom.scan.base.walk.stateFits d) (raw_dense_prefix geom.scan.base.walk.stateFits d) geom
    source target depth origin t ws requested bank hl hRows hr

end P13.Diagnostics.Indexed.PhysicalAdapter
