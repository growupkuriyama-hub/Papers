import P13.PhysicalCounting.OrdinalSurveyTransfer

/-! The first-exit rule factored out for the flagged survey and the
round dispatcher: the extra padding and the branch table do not
alter the local command's possible outcomes. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack
open TwoTrack.CommandLoop

def ContinueCall {K Q F c n : ℕ} (D : Driver K Q F c) (x : Fin n→Bool) (cap : ℕ) :
    Result K Q n→Prop
  | .accept => True
  | .reject => False
  | .regular p s => AcceptRun D x cap p s

theorem continue_after_call {K Q F c n : ℕ} (D : Driver K Q F c) (x : Fin n→Bool)
    (cap : ℕ) (p : Fin K) (s : Config Q n) (r : Result K Q n) (cost : ℕ)
    (h : Call D x cap p s r cost) (hCont : ContinueCall D x cap r) :
    AcceptRun D x cap p s := by
  obtain ⟨v,as,a,hE,hB,hRet,_⟩ := h
  cases r with
  | accept => exact .final hE hB hRet
  | reject => exact hCont.elim
  | regular q u => exact .next hE hB hRet hCont

private theorem before_accept_padded {q Q c n : ℕ} (fits : q≤Q) (M : Source q c)
    (x : Fin n→Bool) (exit : Fin q→Bool) (s : Config q n) (as : List (Fin c))
    (h : BeforeExit (pad fits M) x (padExit exit) (mapConfig (Fin.castLE fits) s) as none) :
    BeforeExit M x exit s as none := by
  induction as generalizing s with
  | nil =>
    rcases s with _|(_|⟨_,_,_,_⟩)
    · exact .nil _
    · cases h
    · cases h
  | cons a as ih =>
    cases h with
    | cons hf h =>
      rw [pad_step] at h
      exact .cons (by simpa only [pad_atExit] using hf) (ih _ h)

theorem accept_block_after_first_exit {K Q F c n : ℕ} (B : Fin K→Block c F)
    (fits : ∀ p,(B p).controls≤Q) (entry p : Fin K)
    (branch : Fin K→Fin F→InputSymbol→Symbol→Fin c→CommandLoop.Jump K)
    (x : Fin n→Bool) (cap : ℕ) (s : Config (B p).controls n)
    (hNo : ∀ as, BeforeExit (B p).source x (B p).exit s as none → False) :
    let D := blocks B fits entry branch
    AcceptRun D x cap p (mapConfig (Fin.castLE (fits p)) s) ↔
      ∃ (v : Config (B p).controls n) (as : List (Fin c)) (a : Fin c),
        FirstExit (B p).source x (B p).exit s as v ∧
        BoundedTrace (B p).source x cap s as ∧
        ContinueCall D x cap (resume D x p (mapConfig (Fin.castLE (fits p)) v) a) := by
  let D := blocks B fits entry branch
  have hExit : D.exit p=padExit (B p).exit := by
    funext q
    exact pad_returned_isSome _ q
  dsimp only
  constructor
  · intro h
    cases h with
    | direct hPre _ =>
      rw [hExit] at hPre
      exact (hNo _ (before_accept_padded (fits p) (B p).source x (B p).exit s _ hPre)).elim
    | final hFirst hBound hResume =>
      rw [hExit] at hFirst
      obtain ⟨v,rfl,hE⟩ := pad_first_inverse (fits p) (B p).source x (B p).exit s _ _ hFirst
      exact ⟨v,_,_,hE,(pad_bounded_iff (fits p) (B p).source x s _).mp hBound,by rw [hResume]; trivial⟩
    | next hFirst hBound hResume hCont =>
      rw [hExit] at hFirst
      obtain ⟨v,rfl,hE⟩ := pad_first_inverse (fits p) (B p).source x (B p).exit s _ _ hFirst
      exact ⟨v,_,_,hE,(pad_bounded_iff (fits p) (B p).source x s _).mp hBound,by rw [hResume]; exact hCont⟩
  · rintro ⟨v,as,a,hE,hB,hCont⟩
    obtain ⟨hF,hBound⟩ := (padded_block_returns B fits entry p branch x s v as).mpr ⟨hE,hB⟩
    exact continue_after_call D x cap p _ _ _ ⟨_,as,a,hF,hBound,rfl,rfl⟩ hCont

theorem accept_deterministic_block_exit {K Q F c n : ℕ} (B : Fin K→Block c F)
    (fits : ∀ p,(B p).controls≤Q) (entry p : Fin K)
    (branch : Fin K→Fin F→InputSymbol→Symbol→Fin c→CommandLoop.Jump K)
    (x : Fin n→Bool) (cap : ℕ) (s u : Config (B p).controls n) (as : List (Fin c))
    (hE : FirstExit (B p).source x (B p).exit s as u)
    (hB : BoundedTrace (B p).source x cap s as)
    (hBlind : ∀ s a d, TwoTrack.step (B p).source x s a=TwoTrack.step (B p).source x s d) :
    let D := blocks B fits entry branch
    AcceptRun D x cap p (mapConfig (Fin.castLE (fits p)) s) ↔
      ∃ a, ContinueCall D x cap (resume D x p (mapConfig (Fin.castLE (fits p)) u) a) := by
  let D := blocks B fits entry branch
  have hNo (ys : List (Fin c)) (h : BeforeExit (B p).source x (B p).exit s ys none) : False :=
    hE.before_not_accepted hBlind h rfl
  have hFirst := accept_block_after_first_exit B fits entry p branch x cap s hNo
  dsimp only at hFirst ⊢
  rw [hFirst]
  constructor
  · rintro ⟨v,ys,a,hV,_,hCont⟩
    rw [hV.same_result hBlind hE] at hCont
    exact ⟨a,hCont⟩
  · rintro ⟨a,hCont⟩
    exact ⟨_,_,a,hE,hB,hCont⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
