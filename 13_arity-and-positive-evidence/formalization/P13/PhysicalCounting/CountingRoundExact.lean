import P13.PhysicalCounting.CountingRoundPost
import P13.LogspaceRuntime.CountingRoundMachine

/-! Exact count produced by the physical descending outer round.
Every remaining target is tested once against the certified old
layer; the actual next-count register accumulates only true hits. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph.Stream
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.FixedTyping.LabelledGraph.Stream.Machine
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

def RoundReturnedCount {C n : ℕ} (L : CountingRoundLayout C) (origin width v : ℕ) :
    Config (8*L.control+1) n→Prop :=
  fun cfg => ∃ (t : ℕ→Symbol) (ws : List (Row C)),
    cfg=alignedAt AcceptReturn.returnPC 0 origin t ∧ ws.length=width ∧ Rows t (origin+1) ws ∧
    value (column L.nextCount ws)=v

theorem round_return_count_iff {C n : ℕ} (L : CountingRoundLayout C)
    (origin width v : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hLen : ws.length=width) (hRows : Rows t (origin+1) ws) :
    RoundReturnedCount (n:=n) L origin width v (alignedAt AcceptReturn.returnPC 0 origin t) ↔
      v=value (column L.nextCount ws) := by
  constructor
  · rintro ⟨u,zs,hEq,hL,hD,hVal⟩
    have ht := congrArg bankTape hEq
    change some t=some u at ht
    have htu := Option.some.inj ht
    subst u
    rw [←same_rows hRows hD (hLen.trans hL.symm)] at hVal
    exact hVal.symm
  · intro h
    exact ⟨t,ws,rfl,hLen,hRows,h.symm⟩

theorem physical_counting_round_on {C n m b w width N : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source : WalkV n m b) (depth rem cnt result origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hLen : ws.length=width) (hFixed : L.survey.scan.walk.fixedBank n m b w ws)
    (hSource : value (column L.survey.scan.source ws)=source.val)
    (hDepth : value (column L.survey.scan.depth ws)=depth)
    (hPrior : value (column L.survey.scan.expected ws)=(layer (adjacencyStep (ordinalEdge d)) source depth).card)
    (hRem : value (column L.survey.target ws)=rem) (hCount : value (column L.nextCount ws)=cnt)
    (hCap : rem+cnt≤vertexWidth n m b)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let e := ordinalEdge (b:=b) d
    let yes := fun target => @decide (∃ g∈layer (adjacencyStep e) source depth,stutteringEdge e g target=true)
      (Classical.propDecidable _)
    RoundPost L x (origin+1+C*width) 0 origin t (RoundReturnedCount L origin width result) ↔
      result=cnt+(down (ordinalVertex source) rem).countP yes := by
  classical
  let e := ordinalEdge (b:=b) d
  let yes := fun target => @decide (∃ g∈layer (adjacencyStep e) source depth,stutteringEdge e g target=true)
    (Classical.propDecidable _)
  let cap := origin+1+C*width
  let z := L.survey.scan.walk.edge.zero
  let P : Config (8*L.control+1) N→Prop := RoundReturnedCount L origin width result
  change RoundPost L x cap 0 origin t P ↔ result=cnt+(down (ordinalVertex source) rem).countP yes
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
    have h := round_zero_return L x origin t ws hz hRem hl hRows (by rwa [hLen]) P
    rw [hLen] at h
    rw [h]
    have hh := round_return_count_iff (n:=N) L origin width result t ws hLen hRows
    simpa only [hCount,down,List.countP_nil,Nat.add_zero] using hh
  | succ rem ih =>
    let target : WalkV n m b := ⟨rem,by omega⟩
    have hDown : down (ordinalVertex source) (rem+1)=target::down (ordinalVertex source) rem := by
      simp [down,ordinalVertex,target,show rem<vertexWidth n m b by omega]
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
    let Q := fun bit : Bool => result=cnt+(if bit then 1 else 0)+(down (ordinalVertex source) rem).countP yes
    have hNext (bit : Bool) (r : ℕ→Symbol) (rs : List (Row C))
        (hDataR : Rows r (origin+1) rs) (hLenR : rs.length=width)
        (hLR : r origin=marker) (hRR : r cap=marker)
        (hFlag : value (column L.survey.flag rs)=(if bit then 1 else 0))
        (hKeepR : SurveyKeeps L.survey us rs) :
        RoundPost L x cap 6 origin r P ↔ Q bit := by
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
      apply h60'.trans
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
      · exact hLY
      · exact hDataY
      · exact hRY
    have hSelected := round_selected_target_post_iff_on L geom d x hx source target depth origin u us hLenU hStatU
      (by rw [hKeepU _ hST,hSource]) hSel (by rw [hKeepU _ hDT,hDepth]) (by rw [hKeepU _ hPT,hPrior])
      hLU hDataU hRU P Q hNext
    dsimp only at hSelected
    rw [h01,h12',hSelected,hDown,List.countP_cons]
    change (∃ bit, (bit=true ↔ ∃ g∈layer (adjacencyStep e) source depth,stutteringEdge e g target=true) ∧ Q bit) ↔ _
    have hy : yes target=true ↔ ∃ g∈layer (adjacencyStep e) source depth,stutteringEdge e g target=true := by simp [yes]
    constructor
    · rintro ⟨bit,hBit,hQ⟩
      have he : bit=yes target := Bool.eq_iff_iff.mpr (hBit.trans hy.symm)
      subst bit
      unfold Q at hQ
      omega
    · intro h
      refine ⟨yes target,hy,?_⟩
      unfold Q
      omega

theorem physical_counting_round {C n m b w width : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source : WalkV n m b) (depth rem cnt result origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hLen : ws.length=width) (hFixed : L.survey.scan.walk.fixedBank n m b w ws)
    (hSource : value (column L.survey.scan.source ws)=source.val)
    (hDepth : value (column L.survey.scan.depth ws)=depth)
    (hPrior : value (column L.survey.scan.expected ws)=(layer (adjacencyStep (ordinalEdge d)) source depth).card)
    (hRem : value (column L.survey.target ws)=rem) (hCount : value (column L.nextCount ws)=cnt)
    (hCap : rem+cnt≤vertexWidth n m b)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let e := ordinalEdge (b:=b) d
    let yes := fun target => @decide (∃ g∈layer (adjacencyStep e) source depth,stutteringEdge e g target=true)
      (Classical.propDecidable _)
    let x := raw geom.survey.scan.base.walk.stateFits d
    RoundPost L x (origin+1+C*width) 0 origin t (RoundReturnedCount L origin width result) ↔
      result=cnt+(down (ordinalVertex source) rem).countP yes :=
  physical_counting_round_on L geom d (raw geom.survey.scan.base.walk.stateFits d) (raw_dense_prefix geom.survey.scan.base.walk.stateFits d)
    source depth rem cnt result origin t ws hLen hFixed hSource hDepth hPrior hRem hCount hCap hl hRows hr

theorem round_predecessor_exact {v : ℕ} (e : Fin v→Fin v→Bool) (s q : Fin v) (depth : ℕ) :
    (∃ g∈layer (adjacencyStep e) s depth,stutteringEdge e g q=true) ↔
      q∈layer (adjacencyStep e) s (depth+1) := by
  rw [mem_layer,walk_next]
  constructor
  · rintro ⟨g,hg,he⟩
    exact .inr ⟨g,(mem_layer _ _ _ _).mp hg,(stutteringEdge_exact e g q).mp he⟩
  · rintro (rfl|⟨g,hg,he⟩)
    · exact ⟨s,(mem_layer _ _ _ _).mpr (.stop _),by simp [stutteringEdge]⟩
    · exact ⟨g,(mem_layer _ _ _ _).mpr hg,(stutteringEdge_exact e g q).mpr he⟩

theorem round_full_count_eq {v : ℕ} (e : Fin v→Fin v→Bool) (s : Fin v) (depth : ℕ) :
    (down (ordinalVertex s) v).countP
        (fun q => @decide (∃ g∈layer (adjacencyStep e) s depth,stutteringEdge e g q=true)
          (Classical.propDecidable _))=
      (layer (adjacencyStep e) s (depth+1)).card := by
  classical
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup ((ordinal_nodup s).filter _)]
  congr 1
  ext q
  simp only [List.mem_toFinset,List.mem_filter,ordinal_mem,true_and,decide_eq_true_eq]
  exact round_predecessor_exact e s q depth

theorem physical_full_counting_round_on {C n m b w width N : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source : WalkV n m b) (depth result origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hLen : ws.length=width) (hFixed : L.survey.scan.walk.fixedBank n m b w ws)
    (hSource : value (column L.survey.scan.source ws)=source.val)
    (hDepth : value (column L.survey.scan.depth ws)=depth)
    (hPrior : value (column L.survey.scan.expected ws)=(layer (adjacencyStep (ordinalEdge d)) source depth).card)
    (hRem : value (column L.survey.target ws)=vertexWidth n m b) (hCount : value (column L.nextCount ws)=0)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    RoundPost L x (origin+1+C*width) 0 origin t
        (RoundReturnedCount L origin width result) ↔
      result=(layer (adjacencyStep (ordinalEdge d)) source (depth+1)).card := by
  have h := physical_counting_round_on L geom d x hx source depth (vertexWidth n m b) 0 result origin t ws hLen hFixed
    hSource hDepth hPrior hRem hCount (by simp) hl hRows hr
  dsimp only at h
  simpa only [Nat.zero_add,round_full_count_eq] using h

theorem physical_full_counting_round {C n m b w width : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source : WalkV n m b) (depth result origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hLen : ws.length=width) (hFixed : L.survey.scan.walk.fixedBank n m b w ws)
    (hSource : value (column L.survey.scan.source ws)=source.val)
    (hDepth : value (column L.survey.scan.depth ws)=depth)
    (hPrior : value (column L.survey.scan.expected ws)=(layer (adjacencyStep (ordinalEdge d)) source depth).card)
    (hRem : value (column L.survey.target ws)=vertexWidth n m b) (hCount : value (column L.nextCount ws)=0)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    RoundPost L (raw geom.survey.scan.base.walk.stateFits d) (origin+1+C*width) 0 origin t
        (RoundReturnedCount L origin width result) ↔
      result=(layer (adjacencyStep (ordinalEdge d)) source (depth+1)).card :=
  physical_full_counting_round_on L geom d (raw geom.survey.scan.base.walk.stateFits d) (raw_dense_prefix geom.survey.scan.base.walk.stateFits d)
    source depth result origin t ws hLen hFixed hSource hDepth hPrior hRem hCount hl hRows hr

theorem physical_round_first_return_exact_on {C n m b w width N : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (x : Fin N→Bool) (hx : DensePrefix x w d)
    (source : WalkV n m b) (depth result origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hLen : ws.length=width) (hFixed : L.survey.scan.walk.fixedBank n m b w ws)
    (hSource : value (column L.survey.scan.source ws)=source.val)
    (hDepth : value (column L.survey.scan.depth ws)=depth)
    (hPrior : value (column L.survey.scan.expected ws)=(layer (adjacencyStep (ordinalEdge d)) source depth).card)
    (hRem : value (column L.survey.target ws)=vertexWidth n m b) (hCount : value (column L.nextCount ws)=0)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let cap := origin+1+C*width
    let s := mapConfig leftPC (mapConfig (pc (0 : Fin 8)) (countingRoundAt L 0 origin t))
    (∃ v as, FirstExit (returningCountingRound L) x AcceptReturn.exit s as v ∧
      BoundedTrace (returningCountingRound L) x cap s as ∧ RoundReturnedCount L origin width result v) ↔
      result=(layer (adjacencyStep (ordinalEdge d)) source (depth+1)).card := by
  dsimp only
  refine (first_return_postcondition (cap:=origin+1+C*width) (countingRoundDriver L)
    x 0 (countingRoundAt L 0 origin t)
    (by intro h; cases h) (RoundReturnedCount L origin width result)).trans ?_
  exact physical_full_counting_round_on L geom d x hx source depth result origin t ws hLen hFixed
    hSource hDepth hPrior hRem hCount hl hRows hr

theorem physical_round_first_return_exact {C n m b w width : ℕ} (L : CountingRoundLayout C)
    (geom : CountingRoundGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (source : WalkV n m b) (depth result origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hLen : ws.length=width) (hFixed : L.survey.scan.walk.fixedBank n m b w ws)
    (hSource : value (column L.survey.scan.source ws)=source.val)
    (hDepth : value (column L.survey.scan.depth ws)=depth)
    (hPrior : value (column L.survey.scan.expected ws)=(layer (adjacencyStep (ordinalEdge d)) source depth).card)
    (hRem : value (column L.survey.target ws)=vertexWidth n m b) (hCount : value (column L.nextCount ws)=0)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let x := raw geom.survey.scan.base.walk.stateFits d
    let cap := origin+1+C*width
    let s := mapConfig leftPC (mapConfig (pc (0 : Fin 8)) (countingRoundAt L 0 origin t))
    (∃ v as, FirstExit (returningCountingRound L) x AcceptReturn.exit s as v ∧
      BoundedTrace (returningCountingRound L) x cap s as ∧ RoundReturnedCount L origin width result v) ↔
      result=(layer (adjacencyStep (ordinalEdge d)) source (depth+1)).card :=
  physical_round_first_return_exact_on L geom d (raw geom.survey.scan.base.walk.stateFits d) (raw_dense_prefix geom.survey.scan.base.walk.stateFits d)
    source depth result origin t ws hLen hFixed hSource hDepth hPrior hRem hCount hl hRows hr

end P13.Diagnostics.Indexed.PhysicalAdapter
