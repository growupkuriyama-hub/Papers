import P13.PhysicalCounting.CountingRoundExact

/-! Universal return shape and caller frame of the physical round.
An arbitrary tape-observing postcondition can pin the exact return;
no malformed successful return is hidden by an existential count. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.FixedTyping.LabelledGraph.Stream.Machine
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

def ReadOnlyRoundCol {C : ℕ} (L : CountingRoundLayout C) (k : Fin C) : Prop :=
  ReadOnlySurveyCol L.survey k ∧ k≠L.survey.target ∧ k≠L.nextCount

def RoundKeeps {C : ℕ} (L : CountingRoundLayout C) (base out : List (Row C)) : Prop :=
  ∀ k, ReadOnlyRoundCol L k → column k out=column k base

theorem RoundKeeps.refl {C : ℕ} (L : CountingRoundLayout C) (ws : List (Row C)) :
    RoundKeeps L ws ws := fun _ _ => rfl

theorem RoundKeeps.target_write {C : ℕ} {L : CountingRoundLayout C} {base a d : List (Row C)}
    (h : RoundKeeps L base a) (h' : ∀ k,k≠L.survey.target→column k d=column k a) :
    RoundKeeps L base d := fun k hk => (h' k hk.2.1).trans (h k hk)

theorem RoundKeeps.count_write {C : ℕ} {L : CountingRoundLayout C} {base a d : List (Row C)}
    (h : RoundKeeps L base a) (h' : ∀ k,k≠L.nextCount→column k d=column k a) :
    RoundKeeps L base d := fun k hk => (h' k hk.2.2).trans (h k hk)

theorem RoundKeeps.survey {C : ℕ} {L : CountingRoundLayout C} {base a d : List (Row C)}
    (h : RoundKeeps L base a) (h' : SurveyKeeps L.survey a d) :
    RoundKeeps L base d := fun k hk => (h' k hk.1).trans (h k hk)

structure RoundReturnBank {C : ℕ} (L : CountingRoundLayout C)
    (origin width : ℕ) (base : List (Row C)) (t : ℕ→Symbol) (ws : List (Row C)) : Prop where
  rowsLength : ws.length=width
  payload : Rows t (origin+1) ws
  leftMarker : t origin=marker
  rightMarker : t (origin+1+C*width)=marker
  keeps : RoundKeeps L base ws
  exhausted : value (column L.survey.target ws)=0

theorem round_survey_post_sound_on {C n m b w width N : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : FlaggedScanBank L.survey w width source target depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (Post : Config (8*L.control+1) N→Prop)
    (h : RoundPost L x (origin+1+C*width) 5 origin t Post) :
    let cap := origin+1+C*width
    ∃ (bit : Bool), ∃ u zs, Rows u (origin+1) zs ∧ zs.length=width ∧ u origin=marker ∧ u cap=marker ∧
      value (column L.survey.flag zs)=(if bit then 1 else 0) ∧ SurveyKeeps L.survey ws zs ∧
      RoundPost L x cap 6 origin u Post := by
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
  obtain ⟨last,hn,h,hPost⟩ := h
  obtain ⟨v,as,a,hE,hB,hC⟩ := (hBlock last).mp h
  obtain ⟨bit,⟨u,zs,rfl,hN,hData,hL,hR,hVal,hKeep⟩,_⟩ :=
    round_survey_call_sound_on L geom d x hx source target depth origin t ws bank hl hRows hr v as hE hB
  change ContinuePending (countingRoundDriver L) x cap last 5 _
    (resume (countingRoundDriver L) x 5
      (mapConfig (Fin.castLE (L.block_fits 5)) (alignedAt AcceptReturn.returnPC 0 origin u)) a) at hC
  rw [round_resume_report L 5 AcceptReturn.returnPC 1 a origin u x hFlag] at hC
  exact ⟨bit,u,zs,hData,hN,hL,hR,hVal,hKeep,⟨last,hn,hC,hPost⟩⟩

theorem round_survey_post_sound {C n m b w width : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source target : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : FlaggedScanBank L.survey w width source target depth
      (layer (adjacencyStep (ordinalEdge d)) source depth).card (vertexWidth n m b) 0 false ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (Post : Config (8*L.control+1) (n*(m*w))→Prop)
    (h : RoundPost L (raw geom.survey.scan.base.walk.stateFits d) (origin+1+C*width) 5 origin t Post) :
    let x := raw geom.survey.scan.base.walk.stateFits d
    let cap := origin+1+C*width
    ∃ (bit : Bool), ∃ u zs, Rows u (origin+1) zs ∧ zs.length=width ∧ u origin=marker ∧ u cap=marker ∧
      value (column L.survey.flag zs)=(if bit then 1 else 0) ∧ SurveyKeeps L.survey ws zs ∧
      RoundPost L x cap 6 origin u Post :=
  round_survey_post_sound_on L geom d (raw geom.survey.scan.base.walk.stateFits d) (raw_dense_prefix geom.survey.scan.base.walk.stateFits d)
    source target depth origin t ws bank hl hRows hr Post h

theorem physical_round_post_shape_on {C n m b w width N : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source : WalkV n m b) (depth rem cnt origin : ℕ) (t : ℕ→Symbol) (ws base : List (Row C))
    (hLen : ws.length=width) (hFixed : L.survey.scan.walk.fixedBank n m b w ws)
    (hSource : value (column L.survey.scan.source ws)=source.val)
    (hDepth : value (column L.survey.scan.depth ws)=depth)
    (hPrior : value (column L.survey.scan.expected ws)=(layer (adjacencyStep (ordinalEdge d)) source depth).card)
    (hRem : value (column L.survey.target ws)=rem) (hCount : value (column L.nextCount ws)=cnt)
    (hCap : rem+cnt≤vertexWidth n m b)
    (hFrame : RoundKeeps L base ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Config (8*L.control+1) N→Prop)
    (h : RoundPost L x (origin+1+C*width) 0 origin t P) :
    ∃ u zs, RoundReturnBank L origin width base u zs ∧ P (alignedAt AcceptReturn.returnPC 0 origin u) := by
  let cap := origin+1+C*width
  let z := L.survey.scan.walk.edge.zero
  let Q : Prop := ∃ u zs, RoundReturnBank L origin width base u zs ∧ P (alignedAt AcceptReturn.returnPC 0 origin u)
  change Q
  have hzPair : (z,0)∈L.survey.scan.walk.constants n m b w := by simp [OracleWalkLayout.constants,z]
  have hST : L.survey.scan.source≠L.survey.target := fun h => geom.survey.targetOutside (by
    rw [←h]; simp [OrdinalSurveyLayout.caller])
  have hDT : L.survey.scan.depth≠L.survey.target := fun h => geom.survey.targetOutside (by
    rw [←h]; simp [OrdinalSurveyLayout.caller])
  have hPT : L.survey.scan.expected≠L.survey.target := fun h => geom.survey.targetOutside (by
    rw [←h]; simp [OrdinalSurveyLayout.caller])
  have hSC : L.survey.scan.source≠L.nextCount := fun h => geom.countNotCaller (by
    rw [←h]; simp [OrdinalSurveyLayout.caller])
  have hDC : L.survey.scan.depth≠L.nextCount := fun h => geom.countNotCaller (by
    rw [←h]; simp [OrdinalSurveyLayout.caller])
  have hPC : L.survey.scan.expected≠L.nextCount := fun h => geom.countNotCaller (by
    rw [←h]; simp [OrdinalSurveyLayout.caller])
  induction rem generalizing cnt t ws with
  | zero =>
    have hz := hFixed _ hzPair
    have h0 := round_zero_return L x origin t ws hz hRem hl hRows (by rwa [hLen]) P
    rw [hLen] at h0
    exact ⟨t,ws,⟨hLen,hRows,hl,hr,hFrame,hRem⟩,h0.mp h⟩
  | succ rem ih =>
    let target : WalkV n m b := ⟨rem,by omega⟩
    have hz := hFixed _ hzPair
    have hPos : 0<value (column L.survey.target ws) := by rw [hRem]; omega
    have h01 : RoundPost L x cap 0 origin t P ↔ RoundPost L x cap 1 origin t P :=
      round_post_congr L x cap 0 1 origin t t P (fun last => by
        simpa only [hLen] using round_positive_guard L x origin t ws hz hPos hl hRows (by rwa [hLen]) last)
    obtain ⟨u,us,hDataU,hLenU,hLU,hRU,hRemU,hKeepU,h12⟩ :=
      round_decrement_iff L x origin t ws hz hPos hl hRows (by rwa [hLen])
    rw [hLen] at hLenU hRU
    have hSel : value (column L.survey.target us)=target.val := by rw [hRem] at hRemU; exact Nat.succ.inj hRemU
    have h12' : RoundPost L x cap 1 origin t P ↔ RoundPost L x cap 2 origin u P :=
      round_post_congr L x cap 1 2 origin t u P (by simpa only [hLen] using h12)
    have hStatU := L.survey.scan.walk.fixed_transport n m b w ws us hFixed
      (fun kv hk => hKeepU kv.1 (geom.targetNotConstant kv hk))
    have hNext (bit : Bool) (r : ℕ→Symbol) (rs : List (Row C))
        (hDataR : Rows r (origin+1) rs) (hLenR : rs.length=width)
        (hLR : r origin=marker) (hRR : r cap=marker)
        (hFlag : value (column L.survey.flag rs)=(if bit then 1 else 0))
        (hKeepR : SurveyKeeps L.survey us rs) :
        RoundPost L x cap 6 origin r P → Q := by
      intro hR
      have hStatR := L.survey.scan.walk.fixed_transport n m b w us rs hStatU
        (fun kv hk => hKeepR kv.1 (counting_round_constant_readonly L geom kv hk))
      have hCountR : value (column L.nextCount rs)=cnt := by
        rw [hKeepR _ geom.outerCount,hKeepU _ geom.different,hCount]
      have hFit : bit=true→value (column L.nextCount rs)+1<2^rs.length := by
        intro _
        rw [hCountR,hLenR]
        have := geom.survey.scan.base.capacity
        omega
      obtain ⟨y,ys,hDataY,hLenY,hLY,hRY,hCntY,hKeepY,h60⟩ :=
        round_tally_iff L x origin r rs bit (hStatR _ hzPair) hFlag hFit hLR hDataR (by rwa [hLenR])
      rw [hLenR] at hLenY hRY
      have h60' := round_post_congr L x cap 6 0 origin r y P (by simpa only [hLenR] using h60)
      apply ih (cnt+(if bit then 1 else 0)) y ys hLenY
      · exact L.survey.scan.walk.fixed_transport n m b w rs ys hStatR
          (fun kv hk => hKeepY kv.1 (geom.countNotConstant kv hk))
      · rw [hKeepY _ hSC,hKeepR _ geom.sourceReadOnly,hKeepU _ hST,hSource]
      · rw [hKeepY _ hDC,hKeepR _ geom.depthReadOnly,hKeepU _ hDT,hDepth]
      · rw [hKeepY _ hPC,hKeepR _ geom.priorReadOnly,hKeepU _ hPT,hPrior]
      · have hRO : ReadOnlySurveyCol L.survey L.survey.target :=
          ⟨geom.survey.targetSafe.1,geom.survey.targetSafe.2.1,geom.survey.targetSafe.2.2,
            fun h => geom.survey.targetOutside (by simp [OrdinalSurveyLayout.caller,h]),
            fun h => geom.survey.targetOutside (by simp [OrdinalSurveyLayout.caller,h]),geom.survey.targetNeFlag⟩
        rw [hKeepY _ geom.different.symm,hKeepR _ hRO,hSel]
      · rw [hCntY,hCountR]
      · cases bit <;> simp <;> omega
      · exact ((hFrame.target_write hKeepU).survey hKeepR).count_write hKeepY
      · exact hLY
      · exact hDataY
      · exact hRY
      · exact h60'.mp hR
    obtain ⟨v,vs,bank,hKeepV,hDataV,hLV,hRV,hReset⟩ :=
      round_reset_pending_on L geom d x source target depth origin u us hLenU hStatU
        (by rw [hKeepU _ hST,hSource]) hSel (by rw [hKeepU _ hDT,hDepth])
        (by rw [hKeepU _ hPT,hPrior]) hLU hDataU hRU
    have h25 := round_post_congr L x cap 2 5 origin u v P hReset
    obtain ⟨bit,r,rs,hDataR,hLenR,hLR,hRR,hFlag,hKeepR,hR⟩ :=
      round_survey_post_sound_on L geom d x hx source target depth origin v vs bank hLV hDataV hRV
        P (h25.mp (h12'.mp (h01.mp h)))
    exact hNext bit r rs hDataR hLenR hLR hRR hFlag (hKeepV.trans hKeepR) hR

theorem physical_round_post_shape {C n m b w width : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source : WalkV n m b) (depth rem cnt origin : ℕ) (t : ℕ→Symbol) (ws base : List (Row C))
    (hLen : ws.length=width) (hFixed : L.survey.scan.walk.fixedBank n m b w ws)
    (hSource : value (column L.survey.scan.source ws)=source.val)
    (hDepth : value (column L.survey.scan.depth ws)=depth)
    (hPrior : value (column L.survey.scan.expected ws)=(layer (adjacencyStep (ordinalEdge d)) source depth).card)
    (hRem : value (column L.survey.target ws)=rem) (hCount : value (column L.nextCount ws)=cnt)
    (hCap : rem+cnt≤vertexWidth n m b)
    (hFrame : RoundKeeps L base ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Config (8*L.control+1) (n*(m*w))→Prop)
    (h : RoundPost L (raw geom.survey.scan.base.walk.stateFits d) (origin+1+C*width) 0 origin t P) :
    ∃ u zs, RoundReturnBank L origin width base u zs ∧ P (alignedAt AcceptReturn.returnPC 0 origin u) :=
  physical_round_post_shape_on L geom d (raw geom.survey.scan.base.walk.stateFits d) (raw_dense_prefix geom.survey.scan.base.walk.stateFits d)
    source depth rem cnt origin t ws base hLen hFixed hSource hDepth hPrior hRem hCount hCap hFrame hl hRows hr P h

theorem physical_round_return_sound_on {C n m b w width N : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hLen : ws.length=width) (hFixed : L.survey.scan.walk.fixedBank n m b w ws)
    (hSource : value (column L.survey.scan.source ws)=source.val)
    (hDepth : value (column L.survey.scan.depth ws)=depth)
    (hPrior : value (column L.survey.scan.expected ws)=(layer (adjacencyStep (ordinalEdge d)) source depth).card)
    (hRem : value (column L.survey.target ws)=vertexWidth n m b) (hCount : value (column L.nextCount ws)=0)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (v : Config (8*L.control+1) N) (as : List (Fin 2))
    (hE : FirstExit (returningCountingRound L) x AcceptReturn.exit
      (mapConfig leftPC (mapConfig (pc (0 : Fin 8)) (countingRoundAt L 0 origin t))) as v)
    (hB : BoundedTrace (returningCountingRound L) x (origin+1+C*width)
      (mapConfig leftPC (mapConfig (pc (0 : Fin 8)) (countingRoundAt L 0 origin t))) as) :
    ∃ u zs, v=alignedAt AcceptReturn.returnPC 0 origin u ∧ RoundReturnBank L origin width ws u zs ∧
      value (column L.nextCount zs)=(layer (adjacencyStep (ordinalEdge d)) source (depth+1)).card := by
  let cap := origin+1+C*width
  have h := first_return_postcondition (cap:=cap) (countingRoundDriver L) x 0
    (countingRoundAt L 0 origin t) (by intro hx; cases hx) (fun r => v=r)
  obtain ⟨u,zs,hBank,hV⟩ := physical_round_post_shape_on L geom d x hx source depth (vertexWidth n m b) 0 origin t ws ws
    hLen hFixed hSource hDepth hPrior hRem hCount (by simp) (.refl L ws) hl hRows hr _ (h.mp ⟨v,as,hE,hB,rfl⟩)
  have he := physical_round_first_return_exact_on L geom d x hx source depth (value (column L.nextCount zs)) origin t ws
    hLen hFixed hSource hDepth hPrior hRem hCount hl hRows hr
  exact ⟨u,zs,hV,hBank,he.mp ⟨v,as,hE,hB,⟨u,zs,hV,hBank.rowsLength,hBank.payload,rfl⟩⟩⟩

theorem physical_round_return_sound {C n m b w width : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hLen : ws.length=width) (hFixed : L.survey.scan.walk.fixedBank n m b w ws)
    (hSource : value (column L.survey.scan.source ws)=source.val)
    (hDepth : value (column L.survey.scan.depth ws)=depth)
    (hPrior : value (column L.survey.scan.expected ws)=(layer (adjacencyStep (ordinalEdge d)) source depth).card)
    (hRem : value (column L.survey.target ws)=vertexWidth n m b) (hCount : value (column L.nextCount ws)=0)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (v : Config (8*L.control+1) (n*(m*w))) (as : List (Fin 2))
    (hE : FirstExit (returningCountingRound L) (raw geom.survey.scan.base.walk.stateFits d) AcceptReturn.exit
      (mapConfig leftPC (mapConfig (pc (0 : Fin 8)) (countingRoundAt L 0 origin t))) as v)
    (hB : BoundedTrace (returningCountingRound L) (raw geom.survey.scan.base.walk.stateFits d) (origin+1+C*width)
      (mapConfig leftPC (mapConfig (pc (0 : Fin 8)) (countingRoundAt L 0 origin t))) as) :
    ∃ u zs, v=alignedAt AcceptReturn.returnPC 0 origin u ∧ RoundReturnBank L origin width ws u zs ∧
      value (column L.nextCount zs)=(layer (adjacencyStep (ordinalEdge d)) source (depth+1)).card :=
  physical_round_return_sound_on L geom d (raw geom.survey.scan.base.walk.stateFits d) (raw_dense_prefix geom.survey.scan.base.walk.stateFits d)
    source depth origin t ws hLen hFixed hSource hDepth hPrior hRem hCount hl hRows hr v as hE hB

theorem physical_round_return_complete_on {C n m b w width N : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hLen : ws.length=width) (hFixed : L.survey.scan.walk.fixedBank n m b w ws)
    (hSource : value (column L.survey.scan.source ws)=source.val)
    (hDepth : value (column L.survey.scan.depth ws)=depth)
    (hPrior : value (column L.survey.scan.expected ws)=(layer (adjacencyStep (ordinalEdge d)) source depth).card)
    (hRem : value (column L.survey.target ws)=vertexWidth n m b) (hCount : value (column L.nextCount ws)=0)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let cap := origin+1+C*width
    let start := mapConfig leftPC (mapConfig (pc (0 : Fin 8)) (countingRoundAt L 0 origin t))
    ∃ (u : ℕ→Symbol) (zs : List (Row C)) (as : List (Fin 2)),
      FirstExit (returningCountingRound L) x AcceptReturn.exit start as (alignedAt AcceptReturn.returnPC 0 origin u) ∧
      BoundedTrace (returningCountingRound L) x cap start as ∧ RoundReturnBank L origin width ws u zs ∧
      value (column L.nextCount zs)=(layer (adjacencyStep (ordinalEdge d)) source (depth+1)).card := by
  obtain ⟨v,as,hE,hB,_⟩ := (physical_round_first_return_exact_on L geom d x hx source depth _ origin t ws
    hLen hFixed hSource hDepth hPrior hRem hCount hl hRows hr).mpr rfl
  obtain ⟨u,zs,rfl,hBank,hV⟩ := physical_round_return_sound_on L geom d x hx source depth origin t ws
    hLen hFixed hSource hDepth hPrior hRem hCount hl hRows hr v as hE hB
  exact ⟨u,zs,as,hE,hB,hBank,hV⟩

theorem physical_round_return_complete {C n m b w width : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source : WalkV n m b) (depth origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hLen : ws.length=width) (hFixed : L.survey.scan.walk.fixedBank n m b w ws)
    (hSource : value (column L.survey.scan.source ws)=source.val)
    (hDepth : value (column L.survey.scan.depth ws)=depth)
    (hPrior : value (column L.survey.scan.expected ws)=(layer (adjacencyStep (ordinalEdge d)) source depth).card)
    (hRem : value (column L.survey.target ws)=vertexWidth n m b) (hCount : value (column L.nextCount ws)=0)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let x := raw geom.survey.scan.base.walk.stateFits d
    let cap := origin+1+C*width
    let start := mapConfig leftPC (mapConfig (pc (0 : Fin 8)) (countingRoundAt L 0 origin t))
    ∃ (u : ℕ→Symbol) (zs : List (Row C)) (as : List (Fin 2)),
      FirstExit (returningCountingRound L) x AcceptReturn.exit start as (alignedAt AcceptReturn.returnPC 0 origin u) ∧
      BoundedTrace (returningCountingRound L) x cap start as ∧ RoundReturnBank L origin width ws u zs ∧
      value (column L.nextCount zs)=(layer (adjacencyStep (ordinalEdge d)) source (depth+1)).card :=
  physical_round_return_complete_on L geom d (raw geom.survey.scan.base.walk.stateFits d) (raw_dense_prefix geom.survey.scan.base.walk.stateFits d)
    source depth origin t ws hLen hFixed hSource hDepth hPrior hRem hCount hl hRows hr

end P13.Diagnostics.Indexed.PhysicalAdapter
