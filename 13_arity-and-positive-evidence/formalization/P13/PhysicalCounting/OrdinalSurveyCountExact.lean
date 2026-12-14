import P13.PhysicalCounting.OrdinalSurveyCountCalls

/-! Exact descending ordinal count-only survey on the prepared
implicit graph. This checks a claimed count; it is not by itself
an exact measurement of the layer cardinality. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open P11.FixedTyping.LabelledGraph.Stream.Machine
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker)
open TwoTrack.CommandLoop

theorem physical_count_survey {C n m b w width : ℕ} (L : OrdinalSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : SurveyCountGeometry L n m b w width)
    (source : WalkV n m b) (depth expected rem cnt : ℕ) (origin : ℕ) (t : ℕ→Symbol)
    (ws : List (Row C)) (bank : SurveyCountBank L w width source depth expected rem cnt ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    SurveyAt L (raw geom.base.walk.stateFits d) (origin+1+C*width) 0 origin t ↔
      ∃ gained, Survey (adjacencyStep (ordinalEdge d)) source depth (fun _ => false)
        (down (ordinalVertex source) rem) gained false ∧ cnt+gained=expected := by
  let x := raw geom.base.walk.stateFits d
  let cap := origin+1+C*width
  let edge := adjacencyStep (ordinalEdge (b:=b) d)
  let V (r c : ℕ) := ∃ gained, Survey edge source depth (fun _ => false)
    (down (ordinalVertex source) r) gained false ∧ c+gained=expected
  change SurveyAt L x cap 0 origin t ↔ V rem cnt
  induction rem generalizing cnt t ws with
  | zero =>
    have h0 := survey_count_guard L d geom origin t ws source depth expected 0 cnt bank hl hRows hr
    have h7 := survey_count_compare L d geom origin t ws source depth expected 0 cnt bank hl hRows hr
    have h : SurveyAt L x cap 0 origin t ↔ cnt=expected := h0.trans h7
    rw [h]
    constructor
    · intro he
      exact ⟨0,.done,by simpa using he⟩
    · rintro ⟨g,hg,he⟩
      change Survey edge source depth (fun _ => false) [] g false at hg
      cases hg
      simpa using he
  | succ rem ih =>
    have hBudget := bank.cap
    have hLt : rem<vertexWidth n m b := by omega
    let g : WalkV n m b := ⟨rem,hLt⟩
    have hList : down (ordinalVertex source) (rem+1)=g::down (ordinalVertex source) rem := by
      simp [down,ordinalVertex,g,hLt]
    have hGuard := survey_count_guard L d geom origin t ws source depth expected (rem+1) cnt bank hl hRows hr
    have h01 : SurveyAt L x cap 0 origin t ↔ SurveyAt L x cap 1 origin t := by
      simpa using hGuard
    obtain ⟨u,us,bankU,hDataU,hLeftU,hRightU,hDec⟩ :=
      survey_count_decrement L d geom origin t ws source depth expected rem cnt bank hl hRows hr
    have hSkip : SurveyAt L x cap 0 origin u ↔ V rem cnt :=
      ih cnt u us bankU hLeftU hDataU hRightU
    obtain ⟨v,vs,hWalkBank,hDataV,hLeftV,hRightV,hFrameV,hSeed⟩ :=
      survey_seed_continuation L geom.base d origin u us g source depth bankU.widthReady
        bankU.fixed bankU.sourceReady bankU.remainingReady bankU.depthReady hLeftU hDataU hRightU
    have bankV := bankU.reframe hWalkBank.length hWalkBank.fixed hFrameV
    have hNext (r : ℕ→Symbol) (rs : List (Row C))
        (hReached : WalkBank L.walk n m b w width (.finish g g) rs)
        (hDataR : Rows r (origin+1) rs) (hLeftR : r origin=marker) (hRightR : r cap=marker)
        (hKeep : ∀ k∈L.caller,column k rs=column k vs) :
        SurveyAt L x cap 6 origin r ↔ V rem (cnt+1) := by
      have bankR := bankV.reframe hReached.length hReached.fixed hKeep
      obtain ⟨z,zs,bankZ,hDataZ,hLeftZ,hRightZ,hInc⟩ :=
        survey_count_increment L d geom origin r rs source depth expected rem cnt bankR
          (by omega) hLeftR hDataR hRightR
      exact hInc.trans (ih (cnt+1) z zs bankZ hLeftZ hDataZ hRightZ)
    have hInclude : SurveyAt L x cap 2 origin u ↔ Walk edge g depth source ∧ V rem (cnt+1) :=
      hSeed.trans (survey_include_walk_iff L geom.base d origin v vs g source depth hWalkBank
        hLeftV hDataV hRightV _ hNext)
    rw [h01,hDec,hSkip,hInclude]
    change (V rem cnt ∨ (Walk edge g depth source ∧ V rem (cnt+1))) ↔
      ∃ gained, Survey edge source depth (fun _ => false)
        (down (ordinalVertex source) (rem+1)) gained false ∧ cnt+gained=expected
    rw [hList]
    constructor
    · rintro (⟨gained,hSur,hTotal⟩ | ⟨hWalk,gained,hSur,hTotal⟩)
      · exact ⟨gained,.skip hSur,hTotal⟩
      · exact ⟨gained+1,.count hWalk hSur,by omega⟩
    · rintro ⟨gained,hSur,hTotal⟩
      cases hSur with
      | skip hTail => exact .inl ⟨_,hTail,hTotal⟩
      | count hWalk hTail => exact .inr ⟨hWalk,_,hTail,by omega⟩

theorem compiled_count_only_survey {C n m b w width : ℕ} (L : OrdinalSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : SurveyCountGeometry L n m b w width)
    (source : WalkV n m b) (depth expected origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : SurveyCountBank L w width source depth expected (vertexWidth n m b) 0 ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let D := ordinalSurveyDriver L
    let x := raw geom.base.walk.stateFits d
    let M := compile (CommandLoop.program D)
    let u := encode (mapConfig (pc (0 : Fin 8)) (ordinalSurveyAt L 0 origin t))
    (∃ as, Within M x (2*(origin+1+C*width)+1) u as ∧ read (unboundedStep M x) u as=none) ↔
      Survey (adjacencyStep (ordinalEdge d)) source depth (fun _ => false)
        (down (ordinalVertex source) (vertexWidth n m b)) expected false := by
  dsimp only
  refine (compiled_driver_iff _ _ _ _).trans ((physical_count_survey L d geom source depth expected
    (vertexWidth n m b) 0 origin t ws bank hl hRows hr).trans ?_)
  exact ⟨fun ⟨g,he,h⟩ => by rw [Nat.zero_add] at h; exact h ▸ he,
    fun h => ⟨expected,h,by simp⟩⟩

/-- Count-only acceptance certifies a lower bound on the layer
size. It does not prove equality unless the surrounding inductive
counting round has already supplied the exact cardinality. -/
theorem count_only_survey_iff_le_layer {v : ℕ} (e : Fin v→Fin v→Bool)
    (source : Fin v) (depth expected : ℕ) :
    Survey (adjacencyStep e) source depth (fun _ => false)
      (down (ordinalVertex source) v) expected false ↔
      expected≤(layer (adjacencyStep e) source depth).card := by
  constructor
  · intro h
    obtain ⟨U,hU,hReach,_⟩ := h.sound (ordinal_nodup source)
    rw [←hU]
    exact Finset.card_le_card (fun q hq => (mem_layer _ _ _ _).mpr (hReach q hq).2)
  · intro h
    obtain ⟨U,hU,hSize⟩ := Finset.exists_subset_card_eq h
    obtain ⟨f,hSurvey,hFlag⟩ := Survey.complete (adjacencyStep e) source depth
      (fun _ => false) (down (ordinalVertex source) v) (ordinal_nodup source) U
      (fun q _ => ordinal_mem source q)
      (fun q hq => (mem_layer _ _ _ _).mp (hU hq))
    have hF : f=false := by
      cases f with
      | false => rfl
      | true =>
        obtain ⟨_,_,hNo⟩ := hFlag.mp rfl
        cases hNo
    simpa only [hSize,hF] using hSurvey

end P13.Diagnostics.Indexed.PhysicalAdapter
