import P13.PhysicalCounting.TwoTrackCommandLoop

/-! Inversion at an actual accepting instruction of a dispatcher.
Unlike the existential acceptance certificate this keeps its last
live configuration, so an enclosing loop may use the returned tape. -/
namespace P11.Complexity.WorkTape.TwoTrack.CommandLoop

open P11.FixedTyping.LabelledGraph

inductive Pending {K Q F c n : ℕ} (D : Driver K Q F c) (inp : Fin n → Bool)
    (k : ℕ) (last : Config (K*Q) n) : Fin K → Config Q n → Prop
  | inside {p s t w a} : BeforeExit (D.cmd p) inp (D.exit p) s w t →
      BoundedTrace (D.cmd p) inp k s w → atExit (D.exit p) t=false →
      step (D.cmd p) inp t a=none → last=mapConfig (pc p) t → Pending D inp k last p s
  | final {p s t w a} : FirstExit (D.cmd p) inp (D.exit p) s w t →
      BoundedTrace (D.cmd p) inp k s w → resume D inp p t a=.accept →
      last=mapConfig (pc p) t → Pending D inp k last p s
  | next {p s t w a q u} : FirstExit (D.cmd p) inp (D.exit p) s w t →
      BoundedTrace (D.cmd p) inp k s w → resume D inp p t a=.regular q u →
      Pending D inp k last q u → Pending D inp k last p s

private theorem back {K Q F c n k : ℕ} {D : Driver K Q F c} {inp : Fin n → Bool}
    {p : Fin K} {s : Config Q n} {a : Fin c} {last : Config (K*Q) n}
    (hf : atExit (D.exit p) s=false) (hb : head s≤k)
    (h : Pending D inp k last p (step (D.cmd p) inp s a)) : Pending D inp k last p s := by
  cases h with
  | inside h hs he hstep hlast => exact .inside (.cons hf h) (.cons hb hs) he hstep hlast
  | final h hs hstep hlast => exact .final (.more hf h) (.cons hb hs) hstep hlast
  | next h hs he hu => exact .next (.more hf h) (.cons hb hs) he hu

private theorem terminal_absorbs {q c n : ℕ} (M : Source q c) (inp : Fin n → Bool)
    (s : Config q n) (h : s=none ∨ s=some none) (z : List (Fin c)) :
    read (step M inp) s z=s := by
  rcases h with rfl | rfl <;> induction z with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem pending_of_boundary {K Q F c n k : ℕ} (D : Driver K Q F c) (inp : Fin n → Bool)
    (p : Fin K) (s : Config Q n) (last : Config (K*Q) n) (z : List (Fin c)) (a : Fin c)
    (hl : last≠none) (ha : step (program D) inp last a=none)
    (hb : BoundedTrace (program D) inp k (mapConfig (pc p) s) z)
    (hr : read (step (program D) inp) (mapConfig (pc p) s) z=last) :
    Pending D inp k last p s := by
  induction z generalizing p s with
  | nil =>
    change mapConfig (pc p) s=last at hr
    rw [←hr] at ha
    cases he : atExit (D.exit p) s with
    | false =>
      rw [not_returned_step D inp p s a he,mapConfig_none] at ha
      exact .inside (.nil _) (.nil (by simpa using hb.initial_head_le)) he ha hr.symm
    | true =>
      rw [returned_step D inp p s a he] at ha
      cases hv : resume D inp p s a with
      | accept => exact .final (.done he) (.nil (by simpa using hb.initial_head_le)) hv hr.symm
      | reject => rw [hv] at ha; cases ha
      | regular q u =>
        rw [hv,Result.lower,mapConfig_none] at ha
        subst u
        unfold resume at hv
        split at hv <;> try contradiction
        split at hv <;> try contradiction
        split at hv <;> try contradiction
        split at hv <;> cases hv
  | cons a₀ z ih =>
    cases hb with
    | cons hp hb =>
      rw [read_cons] at hr
      have hp' : head s≤k := by simpa using hp
      cases he : atExit (D.exit p) s with
      | false =>
        rw [not_returned_step D inp p s a₀ he] at hr hb
        exact back he hp' (ih p _ hb hr)
      | true =>
        rw [returned_step D inp p s a₀ he] at hr hb
        cases hv : resume D inp p s a₀ with
        | regular q u =>
          rw [hv] at hb hr
          exact .next (.done he) (.nil hp') hv (ih q u hb hr)
        | reject =>
          rw [hv,Result.lower,terminal_absorbs _ _ _ (.inr rfl)] at hr
          rw [←hr] at ha
          cases ha
        | accept =>
          rw [hv,Result.lower,terminal_absorbs _ _ _ (.inl rfl)] at hr
          exact (hl hr.symm).elim

end P11.Complexity.WorkTape.TwoTrack.CommandLoop
