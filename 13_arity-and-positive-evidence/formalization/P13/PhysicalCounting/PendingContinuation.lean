import P13.PhysicalCounting.BlockContinuation
import P13.PhysicalCounting.ReturnContinuation

/-! The first-exit law with an observed final tape, rather than
mere eventual acceptance. This supports the flagged scan induction
and lets the outer machine read the actual computed hit bit. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack
open TwoTrack.CommandLoop

def ContinuePending {K Q F c n : ℕ} (D : Driver K Q F c) (x : Fin n→Bool) (cap : ℕ)
    (last : Config (K*Q) n) (p : Fin K) (t : Config Q n) : Result K Q n→Prop
  | .accept => last=mapConfig (pc p) t
  | .reject => False
  | .regular q s => Pending D x cap last q s

private theorem before_one_more {q c n : ℕ} {M : Source q c} {x : Fin n→Bool}
    {e : Fin q→Bool} {s t : Config q n} {as : List (Fin c)} (a : Fin c)
    (h : BeforeExit M x e s as t) (hn : atExit e t=false) :
    BeforeExit M x e s (as++[a]) (TwoTrack.step M x t a) := by
  induction h with
  | nil => exact .cons hn (.nil _)
  | cons hf _ ih => exact .cons hf (ih hn)

theorem pending_block_after_first_exit {K Q F c n : ℕ} (B : Fin K→Block c F)
    (fits : ∀ p,(B p).controls≤Q) (entry p : Fin K)
    (branch : Fin K→Fin F→InputSymbol→Symbol→Fin c→CommandLoop.Jump K)
    (x : Fin n→Bool) (cap : ℕ) (s : Config (B p).controls n) (last : Config (K*Q) n)
    (hNo : ∀ as, BeforeExit (B p).source x (B p).exit s as none → False) :
    let D := blocks B fits entry branch
    Pending D x cap last p (mapConfig (Fin.castLE (fits p)) s) ↔
      ∃ (v : Config (B p).controls n) (as : List (Fin c)) (a : Fin c),
        FirstExit (B p).source x (B p).exit s as v ∧
        BoundedTrace (B p).source x cap s as ∧
        ContinuePending D x cap last p (mapConfig (Fin.castLE (fits p)) v)
          (resume D x p (mapConfig (Fin.castLE (fits p)) v) a) := by
  let D := blocks B fits entry branch
  have hExit : D.exit p=padExit (B p).exit := by
    funext q
    exact pad_returned_isSome _ q
  dsimp only
  constructor
  · intro h
    cases h with
    | @inside _ _ t as a hPre _ hNot hStep _ =>
      have hb := before_one_more a hPre hNot
      rw [hStep,hExit] at hb
      exact (hNo _ (before_accept_padded (fits p) (B p).source x (B p).exit s _ hb)).elim
    | final hFirst hBound hResume hLast =>
      rw [hExit] at hFirst
      obtain ⟨v,rfl,hE⟩ := pad_first_inverse (fits p) (B p).source x (B p).exit s _ _ hFirst
      exact ⟨v,_,_,hE,(pad_bounded_iff (fits p) (B p).source x s _).mp hBound,by rw [hResume]; exact hLast⟩
    | next hFirst hBound hResume hCont =>
      rw [hExit] at hFirst
      obtain ⟨v,rfl,hE⟩ := pad_first_inverse (fits p) (B p).source x (B p).exit s _ _ hFirst
      exact ⟨v,_,_,hE,(pad_bounded_iff (fits p) (B p).source x s _).mp hBound,by rw [hResume]; exact hCont⟩
  · rintro ⟨v,as,a,hE,hB,hCont⟩
    obtain ⟨hF,hBound⟩ := (padded_block_returns B fits entry p branch x s v as).mpr ⟨hE,hB⟩
    cases r : resume D x p (mapConfig (Fin.castLE (fits p)) v) a with
    | accept =>
      change ContinuePending D x cap last p _ (resume D x p _ a) at hCont
      rw [r] at hCont
      exact .final hF hBound r hCont
    | reject =>
      change ContinuePending D x cap last p _ (resume D x p _ a) at hCont
      rw [r] at hCont
      exact hCont.elim
    | regular q u =>
      change ContinuePending D x cap last p _ (resume D x p _ a) at hCont
      rw [r] at hCont
      exact .next hF hBound r hCont

theorem pending_deterministic_block_exit {K Q F c n : ℕ} (B : Fin K→Block c F)
    (fits : ∀ p,(B p).controls≤Q) (entry p : Fin K)
    (branch : Fin K→Fin F→InputSymbol→Symbol→Fin c→CommandLoop.Jump K)
    (x : Fin n→Bool) (cap : ℕ) (s u : Config (B p).controls n) (as : List (Fin c))
    (last : Config (K*Q) n)
    (hE : FirstExit (B p).source x (B p).exit s as u)
    (hB : BoundedTrace (B p).source x cap s as)
    (hBlind : ∀ s a d, TwoTrack.step (B p).source x s a=TwoTrack.step (B p).source x s d) :
    let D := blocks B fits entry branch
    Pending D x cap last p (mapConfig (Fin.castLE (fits p)) s) ↔
      ∃ a, ContinuePending D x cap last p (mapConfig (Fin.castLE (fits p)) u)
        (resume D x p (mapConfig (Fin.castLE (fits p)) u) a) := by
  have hNo (ys : List (Fin c)) (h : BeforeExit (B p).source x (B p).exit s ys none) : False :=
    hE.before_not_accepted hBlind h rfl
  have hFirst := pending_block_after_first_exit B fits entry p branch x cap s last hNo
  dsimp only at hFirst ⊢
  rw [hFirst]
  constructor
  · rintro ⟨v,ys,a,hV,_,hCont⟩
    rw [hV.same_result hBlind hE] at hCont
    exact ⟨a,hCont⟩
  · rintro ⟨a,hCont⟩
    exact ⟨_,_,a,hE,hB,hCont⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
