import P11.TwoTrackWalkPhases

/-! A generic safety adapter for returning commands. Raw acceptance
inside a command is replaced by absorbing rejection. A genuine
first exit ends in a live state and therefore never uses such an
instruction. Such first returns, including every prefix bound, are
unchanged. -/
namespace P11.Complexity.WorkTape.TwoTrack

open P11.FixedTyping.LabelledGraph
open Outgoing

def returnOnly {q c : ℕ} (M : Source q c) : Source q c where
  initial := M.initial
  action s i t a := match M.action s i t a with
    | .accept => .reject
    | v => v

theorem return_only_no_accept {q c : ℕ} (M : Source q c) : NoAccept (returnOnly M) := by
  intro p i t a
  cases h : M.action p i t a <;> simp [returnOnly,h]

private theorem FirstExit.live {q c n : ℕ} {M : Source q c} {inp : Fin n → Bool}
    {f : Fin q → Bool} {p z : Config q n} {w : List (Fin c)}
    (h : FirstExit M inp f p w z) : ∃ s i j t, p=some (some (s,i,j,t)) := by
  induction h with
  | @done p hp =>
    rcases p with (_ | (_ | ⟨s,i,j,t⟩))
    · simp [atExit] at hp
    · simp [atExit] at hp
    · exact ⟨s,i,j,t,rfl⟩
  | @more p a w z hp h ih =>
    rcases p with (_ | (_ | ⟨s,i,j,t⟩))
    · obtain ⟨s,i,j,t,hh⟩ := ih
      simp [step] at hh
    · obtain ⟨s,i,j,t,hh⟩ := ih
      simp [step] at hh
    · exact ⟨s,i,j,t,rfl⟩

private theorem return_only_step {q c n : ℕ} (M : Source q c) (inp : Fin n → Bool)
    (p : Config q n) (a : Fin c)
    (h : ∃ s i j t, step M inp p a=some (some (s,i,j,t))) :
    step (returnOnly M) inp p a=step M inp p a := by
  rcases p with (_ | (_ | ⟨s,i,j,t⟩))
  · rfl
  · rfl
  cases hm : M.action s (readInput inp i) (t j) a with
  | accept => simp [step,hm] at h
  | reject => simp [step,returnOnly,hm]
  | next p b di dj => simp [step,returnOnly,hm]

private theorem reverse_return_only_step {q c n : ℕ} (M : Source q c) (inp : Fin n → Bool)
    (p : Config q n) (a : Fin c)
    (h : ∃ s i j t, step (returnOnly M) inp p a=some (some (s,i,j,t))) :
    step M inp p a=step (returnOnly M) inp p a := by
  rcases p with (_ | (_ | ⟨s,i,j,t⟩))
  · rfl
  · rfl
  cases hm : M.action s (readInput inp i) (t j) a with
  | accept => simp [step,returnOnly,hm] at h
  | reject => simp [step,returnOnly,hm]
  | next p b di dj => simp [step,returnOnly,hm]

/-- Replacing raw acceptance by rejection cannot create or remove
a returning trace, or change the workspace of any returning prefix. -/
theorem return_only_first_exit_iff {q c n k : ℕ} (M : Source q c) (inp : Fin n → Bool)
    (f : Fin q → Bool) (p z : Config q n) (w : List (Fin c)) :
    (FirstExit (returnOnly M) inp f p w z ∧ BoundedTrace (returnOnly M) inp k p w) ↔
    (FirstExit M inp f p w z ∧ BoundedTrace M inp k p w) := by
  constructor
  · rintro ⟨h,hs⟩
    induction h with
    | done hp => exact ⟨.done hp,.nil hs.initial_head_le⟩
    | @more p a w z hp h ih =>
      cases hs with
      | cons hk hs =>
        obtain ⟨hf,hb⟩ := ih hs
        have hh := reverse_return_only_step M inp p a h.live
        exact ⟨.more hp (hh.symm ▸ hf),.cons hk (hh.symm ▸ hb)⟩
  · rintro ⟨h,hs⟩
    induction h with
    | done hp => exact ⟨.done hp,.nil hs.initial_head_le⟩
    | @more p a w z hp h ih =>
      cases hs with
      | cons hk hs =>
        obtain ⟨hf,hb⟩ := ih hs
        have hh := return_only_step M inp p a h.live
        exact ⟨.more hp (hh.symm ▸ hf),.cons hk (hh.symm ▸ hb)⟩

namespace CommandLoop

/-- Logical acceptance after one physical command returns to its
dispatcher. The dispatcher, not the returning subroutine, is the
only place where this continuation may accept. -/
def Continues {K Q F c n : ℕ} (D : Driver K Q F c) (inp : Fin n → Bool)
    (k : ℕ) : Result K Q n → Prop
  | .accept => True
  | .reject => False
  | .regular p x => AcceptRun D inp k p x

theorem accept_run_via_return {K Q F c n k : ℕ} (D : Driver K Q F c) (inp : Fin n → Bool)
    (p : Fin K) (x : Config Q n)
    (hno : ∀ w, BeforeExit (D.cmd p) inp (D.exit p) x w none → False) :
    AcceptRun D inp k p x ↔
      ∃ y w a, FirstExit (D.cmd p) inp (D.exit p) x w y ∧
        BoundedTrace (D.cmd p) inp k x w ∧ Continues D inp k (resume D inp p y a) := by
  constructor
  · intro h
    cases h with
    | direct hd _ => exact (hno _ hd).elim
    | final hr hs he => exact ⟨_,_,_,hr,hs,by rw [he]; trivial⟩
    | next hr hs he hy => exact ⟨_,_,_,hr,hs,by rw [he]; exact hy⟩
  · rintro ⟨y,w,a,hr,hs,h⟩
    cases he : resume D inp p y a with
    | reject => rw [he] at h; exact h.elim
    | accept => exact .final hr hs he
    | regular q u => rw [he] at h; exact .next hr hs he h

/-- The exact call rule for a block-padded dispatcher. One can
discharge the no-direct-accept assumption uniformly by returnOnly. -/
theorem blocks_accept_via_return {K Q F c n k : ℕ} (B : Fin K → Block c F)
    (fits : ∀ p, (B p).controls≤Q) (entry p : Fin K)
    (branch : Fin K → Fin F → InputSymbol → Symbol → Fin c → Jump K)
    (inp : Fin n → Bool) (x : Config (B p).controls n) (hx : x≠none)
    (hno : NoAccept (B p).source) :
    let D := blocks B fits entry branch
    AcceptRun D inp k p (mapConfig (Fin.castLE (fits p)) x) ↔
      ∃ y w a, FirstExit (B p).source inp (B p).exit x w y ∧
        BoundedTrace (B p).source inp k x w ∧
        Continues D inp k (resume D inp p (mapConfig (Fin.castLE (fits p)) y) a) := by
  let D := blocks B fits entry branch
  have hcmd : D.cmd p=pad (fits p) (B p).source := rfl
  have hexit : D.exit p=padExit (B p).exit := by
    funext v
    exact pad_returned_isSome (B p).returned v
  change AcceptRun D inp k p (mapConfig (Fin.castLE (fits p)) x) ↔ _
  rw [accept_run_via_return D inp p _ (fun w hw => ?_)]
  · constructor
    · rintro ⟨y,w,a,hf,hs,hr⟩
      rw [hcmd,hexit] at hf
      obtain ⟨z,rfl,hz⟩ := pad_first_inverse (fits p) (B p).source inp (B p).exit _ _ _ hf
      rw [hcmd,pad_bounded_iff] at hs
      exact ⟨z,w,a,hz,hs,hr⟩
    · rintro ⟨y,w,a,hf,hs,hr⟩
      obtain ⟨hf',hs'⟩ := (padded_block_returns (k:=k) B fits entry p branch inp _ _ w).mpr ⟨hf,hs⟩
      exact ⟨_,w,a,hf',hs',hr⟩
  · have hr := hw.replay
    rw [hcmd,pad_replay,mapConfig_none] at hr
    exact noAccept_read (B p).source hno inp x w hx hr

end CommandLoop

end P11.Complexity.WorkTape.TwoTrack
