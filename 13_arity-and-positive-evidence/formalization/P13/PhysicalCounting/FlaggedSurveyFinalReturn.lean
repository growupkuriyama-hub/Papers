import P13.PhysicalCounting.FlaggedSurveyPendingHit

/-! The last comparison is nondestructive. An enclosing caller
can therefore read an arbitrary postcondition of the exact
returned flag bank, not a shadow of that bank. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

def FlaggedPost {C n : ℕ} (L : FlaggedSurveyLayout C) (x : Fin n→Bool)
    (cap : ℕ) (p : Fin 12) (b : ℕ) (t : ℕ→Symbol) (P : Config (12*L.control+1) n→Prop) : Prop :=
  ∃ last, last≠none ∧ FlaggedPending L x cap last p b t ∧ P (AcceptReturn.saved last)

theorem flagged_post_is_first_return {C n : ℕ} (L : FlaggedSurveyLayout C) (x : Fin n→Bool)
    (cap : ℕ) (p : Fin 12) (b : ℕ) (t : ℕ→Symbol) (P : Config (12*L.control+1) n→Prop) :
    FlaggedPost L x cap p b t P ↔
      ∃ v as, FirstExit (returningFlaggedSurvey L) x AcceptReturn.exit
        (mapConfig leftPC (mapConfig (pc p) (flaggedSurveyAt L p b t))) as v ∧
        BoundedTrace (returningFlaggedSurvey L) x cap
          (mapConfig leftPC (mapConfig (pc p) (flaggedSurveyAt L p b t))) as ∧ P v :=
  (first_return_postcondition (flaggedSurveyDriver L) x p (flaggedSurveyAt L p b t)
    (by intro h; cases h) P).symm

theorem flagged_final_return_iff {C n : ℕ} (L : FlaggedSurveyLayout C) (x : Fin n→Bool)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker)
    (P : Config (12*L.control+1) n→Prop) :
    FlaggedPost L x (origin+1+C*ws.length) 11 origin t P ↔
      value (column L.scan.count ws)=value (column L.scan.expected ws) ∧
      P (alignedAt AcceptReturn.returnPC 0 origin t) := by
  let cap := origin+1+C*ws.length
  obtain ⟨localPC,as,hE,hB,hRet,_⟩ :=
    compare_report L.scan.expected L.scan.count x origin t ws hl hw hr le_rfl
  let f := flagLabel (decide (value (column L.scan.expected ws)≠value (column L.scan.count ws)))
  have h := fun last => flagged_pending_site_iff L x 11 origin cap t t f last localPC as hE hB hRet
    (compare_block_blind _ _ x)
  let saved : Config (12*L.control) n := mapConfig (pc (11 : Fin 12))
    (mapConfig (Fin.castLE (L.block_fits 11)) (alignedAt localPC 0 origin t))
  have hSaved : AcceptReturn.saved saved=alignedAt AcceptReturn.returnPC 0 origin t := rfl
  have hN : saved≠none := by dsimp [saved]; intro hh; cases hh
  by_cases he : value (column L.scan.count ws)=value (column L.scan.expected ws)
  · have hf : f=0 := by simp [f,he,flagLabel]
    have hLast (last : Config (12*L.control) n) :
        FlaggedPending L x cap last 11 origin t ↔ last=saved := by
      simpa [hf,flaggedReportedResult,flaggedSurveyBranch,ContinuePending,flaggedExitHead,saved] using h last
    constructor
    · rintro ⟨last,_,hP,hData⟩
      rw [(hLast last).mp hP,hSaved] at hData
      exact ⟨he,hData⟩
    · rintro ⟨_,hData⟩
      exact ⟨saved,hN,(hLast saved).mpr rfl,by rwa [hSaved]⟩
  · have hf : f=1 := by simp [f,Ne.symm he,flagLabel]
    have hNone (last : Config (12*L.control) n) : ¬ FlaggedPending L x cap last 11 origin t := by
      simpa [hf,flaggedReportedResult,flaggedSurveyBranch,ContinuePending] using h last
    exact ⟨fun ⟨last,_,hP,_⟩ => (hNone last hP).elim,fun ⟨hEq,_⟩ => (he hEq).elim⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
