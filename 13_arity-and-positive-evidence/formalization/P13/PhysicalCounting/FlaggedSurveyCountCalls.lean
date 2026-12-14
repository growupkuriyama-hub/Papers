import P13.PhysicalCounting.FlaggedSurveyResultBit
import P13.PhysicalCounting.FlaggedScanFrame

/-! The flagged scan's outer counter controls preserve an arbitrary
postcondition on the final returned configuration. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph.Stream.Config
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.CommandLoop
open TwoTrack.Counter (value marker)

theorem flagged_post_congr {C n : ℕ} (L : FlaggedSurveyLayout C) (x : Fin n→Bool)
    (cap : ℕ) (p q : Fin 12) (b : ℕ) (t u : ℕ→Symbol)
    (P : Config (12*L.control+1) n→Prop)
    (h : ∀ last, FlaggedPending L x cap last p b t ↔ FlaggedPending L x cap last q b u) :
    FlaggedPost L x cap p b t P ↔ FlaggedPost L x cap q b u P := by
  unfold FlaggedPost
  simp only [h]

theorem flagged_count_guard_on {C n m b w width N : ℕ} (L : FlaggedSurveyLayout C)
    (x : Fin N→Bool)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source target : WalkV n m b) (depth expected rem cnt : ℕ) (bit : Bool)
    (bank : FlaggedScanBank L w width source target depth expected rem cnt bit ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Config (12*L.control+1) N→Prop) :
    let cap := origin+1+C*width
    FlaggedPost L x cap 0 origin t P ↔ FlaggedPost L x cap (if rem=0 then 11 else 1) origin t P := by
  have hZ := bank.scan.fixed (L.scan.walk.edge.zero,0) (by simp [OracleWalkLayout.constants])
  have hRep := compare_report L.scan.walk.edge.zero L.scan.remaining x origin t ws hl hRows
    (by rwa [bank.scan.widthReady]) le_rfl
  rw [bank.scan.widthReady,hZ,bank.scan.remainingReady] at hRep
  apply flagged_post_congr L x _ _ _ origin t t P
  intro last
  apply flagged_pending_next_iff L x 0 _ origin _ _ t t _ last hRep (compare_block_blind _ _ x)
  intro a
  by_cases he : rem=0
  · simp [he,flagLabel,flaggedReportedResult,flaggedSurveyBranch]
  · simp [he,Ne.symm he,flagLabel,flaggedReportedResult,flaggedSurveyBranch]

theorem flagged_count_guard {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : FlaggedScanGeometry L n m b w width)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source target : WalkV n m b) (depth expected rem cnt : ℕ) (bit : Bool)
    (bank : FlaggedScanBank L w width source target depth expected rem cnt bit ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Config (12*L.control+1) (n*(m*w))→Prop) :
    let x := raw geom.scan.base.walk.stateFits d
    let cap := origin+1+C*width
    FlaggedPost L x cap 0 origin t P ↔ FlaggedPost L x cap (if rem=0 then 11 else 1) origin t P :=
  flagged_count_guard_on L (raw geom.scan.base.walk.stateFits d)
    origin t ws source target depth expected rem cnt bit bank hl hRows hr P

theorem flagged_count_decrement_framed_on {C n m b w width N : ℕ} (L : FlaggedSurveyLayout C)
    (x : Fin N→Bool) (geom : FlaggedScanGeometry L n m b w width)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source target : WalkV n m b) (depth expected rem cnt : ℕ) (bit : Bool)
    (bank : FlaggedScanBank L w width source target depth expected (rem+1) cnt bit ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Config (12*L.control+1) N→Prop) :
    let cap := origin+1+C*width
    ∃ u zs, FlaggedScanBank L w width source target depth expected rem cnt bit zs ∧
      Rows u (origin+1) zs ∧ u origin=marker ∧ u cap=marker ∧ SurveyKeeps L ws zs ∧
      (FlaggedPost L x cap 1 origin t P ↔ FlaggedPost L x cap 0 origin u P ∨ FlaggedPost L x cap 2 origin u P) := by
  let cap := origin+1+C*width
  have hZ := bank.scan.fixed (L.scan.walk.edge.zero,0) (by simp [OracleWalkLayout.constants])
  obtain ⟨u,zs,hRep,hData,hLen,hDec,hKeep,hLeft,hRight⟩ :=
    survey_decrement_report L.scan.walk.edge.zero L.scan.remaining x origin t ws hZ
      (by rw [bank.scan.remainingReady]; omega) hl hRows (by rwa [bank.scan.widthReady])
  have bank' := bank.decrement geom hLen hDec hKeep
  rw [bank.scan.widthReady] at hRep hRight
  refine ⟨u,zs,bank',hData,hLeft,hRight,.of_remaining_update hKeep,?_⟩
  obtain ⟨pc,as,hE,hB,hRet,_⟩ := hRep
  have hStep (last : Config (12*L.control) N) :
      FlaggedPending L x cap last 1 origin t ↔
        FlaggedPending L x cap last 0 origin u ∨ FlaggedPending L x cap last 2 origin u := by
    rw [flagged_pending_site_iff L x 1 origin cap t u 0 last pc as hE hB hRet (arithmetic_blind _ x)]
    constructor
    · rintro ⟨a,ha⟩
      fin_cases a
      · exact .inl ha
      · exact .inr ha
    · rintro (h|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
  constructor
  · rintro ⟨last,hn,he,hP⟩
    rcases (hStep last).mp he with h|h
    · exact .inl ⟨last,hn,h,hP⟩
    · exact .inr ⟨last,hn,h,hP⟩
  · rintro (⟨last,hn,h,hP⟩|⟨last,hn,h,hP⟩)
    · exact ⟨last,hn,(hStep last).mpr (.inl h),hP⟩
    · exact ⟨last,hn,(hStep last).mpr (.inr h),hP⟩

theorem flagged_count_decrement_framed {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : FlaggedScanGeometry L n m b w width)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source target : WalkV n m b) (depth expected rem cnt : ℕ) (bit : Bool)
    (bank : FlaggedScanBank L w width source target depth expected (rem+1) cnt bit ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Config (12*L.control+1) (n*(m*w))→Prop) :
    let x := raw geom.scan.base.walk.stateFits d
    let cap := origin+1+C*width
    ∃ u zs, FlaggedScanBank L w width source target depth expected rem cnt bit zs ∧
      Rows u (origin+1) zs ∧ u origin=marker ∧ u cap=marker ∧ SurveyKeeps L ws zs ∧
      (FlaggedPost L x cap 1 origin t P ↔ FlaggedPost L x cap 0 origin u P ∨ FlaggedPost L x cap 2 origin u P) :=
  flagged_count_decrement_framed_on L (raw geom.scan.base.walk.stateFits d) geom
    origin t ws source target depth expected rem cnt bit bank hl hRows hr P

theorem flagged_count_decrement {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : FlaggedScanGeometry L n m b w width)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source target : WalkV n m b) (depth expected rem cnt : ℕ) (bit : Bool)
    (bank : FlaggedScanBank L w width source target depth expected (rem+1) cnt bit ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Config (12*L.control+1) (n*(m*w))→Prop) :
    let x := raw geom.scan.base.walk.stateFits d
    let cap := origin+1+C*width
    ∃ u zs, FlaggedScanBank L w width source target depth expected rem cnt bit zs ∧
      Rows u (origin+1) zs ∧ u origin=marker ∧ u cap=marker ∧
      (FlaggedPost L x cap 1 origin t P ↔ FlaggedPost L x cap 0 origin u P ∨ FlaggedPost L x cap 2 origin u P) := by
  obtain ⟨u,zs,hBank,hData,hLeft,hRight,_,h⟩ :=
    flagged_count_decrement_framed L d geom origin t ws source target depth expected rem cnt bit bank hl hRows hr P
  exact ⟨u,zs,hBank,hData,hLeft,hRight,h⟩

theorem flagged_count_increment_framed_on {C n m b w width N : ℕ} (L : FlaggedSurveyLayout C)
    (x : Fin N→Bool) (geom : FlaggedScanGeometry L n m b w width)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source target : WalkV n m b) (depth expected rem cnt : ℕ) (bit : Bool)
    (bank : FlaggedScanBank L w width source target depth expected rem cnt bit ws)
    (hCap : rem+cnt+1≤vertexWidth n m b)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Config (12*L.control+1) N→Prop) :
    let cap := origin+1+C*width
    ∃ u zs, FlaggedScanBank L w width source target depth expected rem (cnt+1) bit zs ∧
      Rows u (origin+1) zs ∧ u origin=marker ∧ u cap=marker ∧ SurveyKeeps L ws zs ∧
      (FlaggedPost L x cap 10 origin t P ↔ FlaggedPost L x cap 0 origin u P) := by
  let cap := origin+1+C*width
  have hZ := bank.scan.fixed (L.scan.walk.edge.zero,0) (by simp [OracleWalkLayout.constants])
  have hFit : value (column L.scan.count ws)+1<2^ws.length := by
    rw [bank.scan.countReady,bank.scan.widthReady]
    have := geom.scan.base.capacity
    omega
  obtain ⟨u,zs,hRep,hData,hLen,hInc,hKeep,hLeft,hRight⟩ :=
    survey_increment_report L.scan.walk.edge.zero L.scan.count x origin t ws hZ hFit hl hRows
      (by rwa [bank.scan.widthReady])
  have bank' := bank.increment geom hCap hLen hInc hKeep
  rw [bank.scan.widthReady] at hRep hRight
  refine ⟨u,zs,bank',hData,hLeft,hRight,.of_count_update hKeep,flagged_post_congr L x cap 10 0 origin t u P (fun last =>
    flagged_pending_next_iff L x 10 0 origin cap _ t u 0 last hRep (arithmetic_blind _ x) (fun _ => rfl))⟩

theorem flagged_count_increment_framed {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : FlaggedScanGeometry L n m b w width)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source target : WalkV n m b) (depth expected rem cnt : ℕ) (bit : Bool)
    (bank : FlaggedScanBank L w width source target depth expected rem cnt bit ws)
    (hCap : rem+cnt+1≤vertexWidth n m b)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Config (12*L.control+1) (n*(m*w))→Prop) :
    let x := raw geom.scan.base.walk.stateFits d
    let cap := origin+1+C*width
    ∃ u zs, FlaggedScanBank L w width source target depth expected rem (cnt+1) bit zs ∧
      Rows u (origin+1) zs ∧ u origin=marker ∧ u cap=marker ∧ SurveyKeeps L ws zs ∧
      (FlaggedPost L x cap 10 origin t P ↔ FlaggedPost L x cap 0 origin u P) :=
  flagged_count_increment_framed_on L (raw geom.scan.base.walk.stateFits d) geom
    origin t ws source target depth expected rem cnt bit bank hCap hl hRows hr P

theorem flagged_count_increment {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : FlaggedScanGeometry L n m b w width)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source target : WalkV n m b) (depth expected rem cnt : ℕ) (bit : Bool)
    (bank : FlaggedScanBank L w width source target depth expected rem cnt bit ws)
    (hCap : rem+cnt+1≤vertexWidth n m b)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Config (12*L.control+1) (n*(m*w))→Prop) :
    let x := raw geom.scan.base.walk.stateFits d
    let cap := origin+1+C*width
    ∃ u zs, FlaggedScanBank L w width source target depth expected rem (cnt+1) bit zs ∧
      Rows u (origin+1) zs ∧ u origin=marker ∧ u cap=marker ∧
      (FlaggedPost L x cap 10 origin t P ↔ FlaggedPost L x cap 0 origin u P) := by
  obtain ⟨u,zs,hBank,hData,hLeft,hRight,_,h⟩ :=
    flagged_count_increment_framed L d geom origin t ws source target depth expected rem cnt bit bank hCap hl hRows hr P
  exact ⟨u,zs,hBank,hData,hLeft,hRight,h⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
