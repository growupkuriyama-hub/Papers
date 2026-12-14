import P13.PhysicalCounting.CountingRoundNested

/-! The actual next-layer count is updated only after a genuine hit.
The flag comparison is nondestructive; a miss bypasses the increment. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

theorem round_tally_iff {C n : ℕ} (L : CountingRoundLayout C) (x : Fin n→Bool)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (bit : Bool)
    (hZero : value (column L.survey.scan.walk.edge.zero ws)=0)
    (hBit : value (column L.survey.flag ws)=(if bit then 1 else 0))
    (hFit : bit=true → value (column L.nextCount ws)+1<2^ws.length)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    let cap := origin+1+C*ws.length
    ∃ u zs, Rows u (origin+1) zs ∧ zs.length=ws.length ∧ u origin=marker ∧ u cap=marker ∧
      value (column L.nextCount zs)=value (column L.nextCount ws)+(if bit then 1 else 0) ∧
      (∀ k,k≠L.nextCount→column k zs=column k ws) ∧
      ∀ last, RoundPending L x cap last 6 origin t ↔ RoundPending L x cap last 0 origin u := by
  let cap := origin+1+C*ws.length
  have hRep := compare_report L.survey.scan.walk.edge.zero L.survey.flag x origin t ws hl hRows hr le_rfl
  rw [hZero,hBit] at hRep
  cases bit with
  | false =>
    have h : Block.Report (L.block 6) x cap origin t 0 origin t (4*(C*ws.length)+3) := by simpa using hRep
    exact ⟨t,ws,hRows,rfl,hl,hr,by simp,fun _ _=>rfl,fun last =>
      round_pending_next_iff L x 6 0 origin cap _ t t 0 last h (compare_block_blind _ _ x) rfl⟩
  | true =>
    have h : Block.Report (L.block 6) x cap origin t 1 origin t (4*(C*ws.length)+3) := by simpa using hRep
    obtain ⟨u,zs,hIncr,hData,hN,hV,hKeep,hL,hR⟩ :=
      survey_increment_report L.survey.scan.walk.edge.zero L.nextCount x origin t ws hZero (hFit rfl) hl hRows hr
    refine ⟨u,zs,hData,hN,hL,hR,hV,hKeep,fun last => ?_⟩
    have h1 := round_pending_next_iff L x 6 7 origin cap _ t t 1 last h (compare_block_blind _ _ x) rfl
    have h2 := round_pending_next_iff L x 7 0 origin cap _ t u 0 last hIncr (arithmetic_blind _ x) rfl
    exact h1.trans h2

theorem round_decrement_iff {C n : ℕ} (L : CountingRoundLayout C) (x : Fin n→Bool)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZero : value (column L.survey.scan.walk.edge.zero ws)=0)
    (hPos : 0<value (column L.survey.target ws))
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    let cap := origin+1+C*ws.length
    ∃ u zs, Rows u (origin+1) zs ∧ zs.length=ws.length ∧ u origin=marker ∧ u cap=marker ∧
      value (column L.survey.target zs)+1=value (column L.survey.target ws) ∧
      (∀ k,k≠L.survey.target→column k zs=column k ws) ∧
      ∀ last, RoundPending L x cap last 1 origin t ↔ RoundPending L x cap last 2 origin u := by
  obtain ⟨u,zs,hRep,hData,hN,hV,hKeep,hL,hR⟩ :=
    survey_decrement_report L.survey.scan.walk.edge.zero L.survey.target x origin t ws hZero hPos hl hRows hr
  exact ⟨u,zs,hData,hN,hL,hR,hV,hKeep,fun last =>
    round_pending_next_iff L x 1 2 origin _ _ t u 0 last hRep (arithmetic_blind _ x) rfl⟩

def RoundPost {C n : ℕ} (L : CountingRoundLayout C) (x : Fin n→Bool)
    (cap : ℕ) (p : Fin 8) (b : ℕ) (t : ℕ→Symbol) (P : Config (8*L.control+1) n→Prop) : Prop :=
  ∃ last,last≠none ∧ RoundPending L x cap last p b t ∧ P (AcceptReturn.saved last)

theorem round_zero_return {C n : ℕ} (L : CountingRoundLayout C) (x : Fin n→Bool)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZero : value (column L.survey.scan.walk.edge.zero ws)=0)
    (hz : value (column L.survey.target ws)=0)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker)
    (P : Config (8*L.control+1) n→Prop) :
    RoundPost L x (origin+1+C*ws.length) 0 origin t P ↔
      P (alignedAt AcceptReturn.returnPC 0 origin t) := by
  let cap := origin+1+C*ws.length
  have hRep := compare_report L.survey.scan.walk.edge.zero L.survey.target x origin t ws hl hRows hr le_rfl
  rw [hZero,hz] at hRep
  have h : Block.Report (L.block 0) x cap origin t 0 origin t (4*(C*ws.length)+3) := by simpa using hRep
  obtain ⟨cp,as,hE,hB,hF,_⟩ := h
  let endCfg : Config (8*L.control) n := mapConfig (pc (0 : Fin 8))
      (mapConfig (Fin.castLE (L.block_fits 0)) (alignedAt cp 0 origin t))
  have hn : endCfg≠none := by dsimp [endCfg]; intro h; cases h
  have hSaved : AcceptReturn.saved endCfg=alignedAt AcceptReturn.returnPC 0 origin t := rfl
  have last_iff (last : Config (8*L.control) n) :
      RoundPending L x cap last 0 origin t ↔ last=endCfg :=
    round_pending_site_iff L x 0 origin cap t t 0 last cp as hE hB hF (compare_block_blind _ _ x)
  constructor
  · rintro ⟨last,_,hL,hP⟩
    rw [(last_iff last).mp hL,hSaved] at hP
    exact hP
  · intro hP
    exact ⟨endCfg,hn,(last_iff endCfg).mpr rfl,by rwa [hSaved]⟩

theorem round_positive_guard {C n : ℕ} (L : CountingRoundLayout C) (x : Fin n→Bool)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZero : value (column L.survey.scan.walk.edge.zero ws)=0)
    (hz : 0<value (column L.survey.target ws))
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker)
    (last : Config (8*L.control) n) :
    RoundPending L x (origin+1+C*ws.length) last 0 origin t ↔
      RoundPending L x (origin+1+C*ws.length) last 1 origin t := by
  have hRep := compare_report L.survey.scan.walk.edge.zero L.survey.target x origin t ws hl hRows hr le_rfl
  rw [hZero] at hRep
  have hz' : 0≠value (column L.survey.target ws) := Nat.ne_of_lt hz
  have h : Block.Report (L.block 0) x (origin+1+C*ws.length) origin t 1 origin t (4*(C*ws.length)+3) := by
    simpa [hz'] using hRep
  exact round_pending_next_iff L x 0 1 origin _ _ t t 1 last h (compare_block_blind _ _ x) rfl

end P13.Diagnostics.Indexed.PhysicalAdapter
