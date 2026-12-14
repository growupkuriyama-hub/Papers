import P13.PhysicalCounting.TwoTrackAcceptReturn

/-! A generic first-return postcondition for a nested dispatcher.
The postcondition may observe the actual returned tape; it is not
limited to existence of acceptance or a computed shadow result. -/
namespace P11.Complexity.WorkTape.TwoTrack.CommandLoop
open P11.FixedTyping.LabelledGraph

private theorem prefix_bounded {q n c cap : ℕ} {M : Source q c} {x : Fin n→Bool}
    {s : Config q n} (a b : List (Fin c)) (h : BoundedTrace M x cap s (a++b)) :
    BoundedTrace M x cap s a := by
  induction a generalizing s with
  | nil => exact .nil h.initial_head_le
  | cons a as ih =>
    cases h with
    | cons h₀ h₁ => exact .cons h₀ (ih h₁)

theorem Pending.replay {K Q F c n cap : ℕ}
    (D : Driver K Q F c) (x : Fin n→Bool)
    {last : Config (K*Q) n} {p : Fin K} {s : Config Q n}
    (h : Pending D x cap last p s) :
    ∃ ys a, BoundedTrace (program D) x cap (mapConfig (pc p) s) ys ∧
      read (TwoTrack.step (program D) x) (mapConfig (pc p) s) ys=last ∧
      TwoTrack.step (program D) x last a=none := by
  induction h with
  | @inside p s t as a hPre hBound hNot hStep hLast =>
    obtain ⟨he,hsp⟩ := lift_prefix D x p hPre hBound
    exact ⟨as,a,hsp,he.trans hLast.symm,by rw [hLast,not_returned_step D x p t a hNot,hStep]; rfl⟩
  | @final p s t as a hE hBound hRet hLast =>
    obtain ⟨he,hsp⟩ := lift_prefix D x p hE.before hBound
    refine ⟨as,a,hsp,he.trans hLast.symm,?_⟩
    rw [hLast,returned_step D x p t a hE.at_end,hRet]
    rfl
  | @next p s t as a q u hE hBound hRet _ ih =>
    obtain ⟨ys,j,hY,hRead,hStep⟩ := ih
    obtain ⟨he,hsp⟩ := lift_prefix D x p hE.before hBound
    have hNext := returned_step D x p t a hE.at_end
    rw [hRet] at hNext
    change TwoTrack.step (program D) x (mapConfig (pc p) t) a=mapConfig (pc q) u at hNext
    have hTail : BoundedTrace (program D) x cap (mapConfig (pc p) t) (a::ys) :=
      .cons (by rw [←he]; exact last_head hsp) (by rwa [hNext])
    refine ⟨as++a::ys,j,hsp.append (he.symm ▸ hTail),?_,hStep⟩
    rw [read_append,he,read_cons,hNext,hRead]

theorem first_return_postcondition {K Q F c n cap : ℕ}
    (D : Driver K Q F c) (x : Fin n→Bool) (p : Fin K) (s : Config Q n)
    (hInitial : mapConfig (pc p) s≠none) (P : Config (K*Q+1) n→Prop) :
    let src := AcceptReturn.program (program D)
    let start := mapConfig leftPC (mapConfig (pc p) s)
    (∃ u as, FirstExit src x AcceptReturn.exit start as u ∧
      BoundedTrace src x cap start as ∧ P u) ↔
      ∃ last, last≠none ∧ Pending D x cap last p s ∧ P (AcceptReturn.saved last) := by
  constructor
  · rintro ⟨u,as,hE,hB,hP⟩
    obtain ⟨ys,a,last,rfl,rfl,hRead,hLive,hStep,hBound⟩ :=
      AcceptReturn.to_acceptance (program D) x _ u as hInitial hE hB
    exact ⟨last,hLive,pending_of_boundary D x p s last ys a hLive hStep (prefix_bounded ys [a] hBound) hRead,hP⟩
  · rintro ⟨last,hLive,hP,hPost⟩
    obtain ⟨ys,a,hBound,hRead,hStep⟩ := hP.replay D x
    obtain ⟨hE,hB⟩ :=
      AcceptReturn.at_accepting_boundary (program D) x _ _ ys a hRead hLive hStep hBound
    exact ⟨_,ys++[a],hE,hB,hPost⟩

end P11.Complexity.WorkTape.TwoTrack.CommandLoop
