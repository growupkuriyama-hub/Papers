import P13.PhysicalCounting.TwoTrackDeterministicCall
import P13.PhysicalFirstExitLink

/-! A bounded, choice-independent prefix is reusable in both directions:
it can be pulled out of every accepting run, and it preserves a space
bound on all traces, even ones ending before the prefix completes. -/
namespace P11.Complexity.WorkTape.TwoTrack
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter

inductive ForcedBefore {q c N : ℕ} (M : Source q c) (x : Fin N→Bool) (cap : ℕ)
    (exit : Fin q→Bool) : Config q N→Config q N→Prop
  | nil {p} : head p≤cap → ForcedBefore M x cap exit p p
  | more {p u v} : head p≤cap → atExit exit p=false →
      (∀ a, step M x p a=u) → ForcedBefore M x cap exit u v → ForcedBefore M x cap exit p v

theorem ForcedBefore.entry_bound {q c N cap : ℕ} {M : Source q c} {x : Fin N→Bool}
    {f : Fin q→Bool} {p u : Config q N} (h : ForcedBefore M x cap f p u) : head p≤cap := by
  cases h <;> assumption

theorem ForcedBefore.final_bound {q c N cap : ℕ} {M : Source q c} {x : Fin N→Bool}
    {f : Fin q→Bool} {p u : Config q N} (h : ForcedBefore M x cap f p u) : head u≤cap := by
  induction h <;> assumption

theorem FirstExit.forced_before {q N c cap : ℕ} {M : Source q 1} {x : Fin N→Bool}
    {f : Fin q→Bool} {p u : Config q N} {as : List (Fin 1)}
    (h : FirstExit M x f p as u) (hB : BoundedTrace M x cap p as) :
    ForcedBefore (TwoTrack.singleChoice M c) x cap f p u := by
  induction h with
  | done => exact .nil hB.initial_head_le
  | @more p a as u hp _ ih =>
    cases hB with
    | cons hb hB =>
      exact .more hb hp (fun z => by rw [singleChoice_step,Subsingleton.elim (0 : Fin 1) a]) (ih hB)

theorem FirstExit.forced_unique {q N cap : ℕ} {M : Source q 1} {x : Fin N→Bool}
    {f : Fin q→Bool} {p u : Config q N} {as : List (Fin 1)} (h : FirstExit M x f p as u)
    (hB : BoundedTrace M x cap p as) :
    ForcedBefore M x cap f p u := by
  induction h with
  | done => exact .nil hB.initial_head_le
  | @more p a as u hp _ ih =>
    cases hB with
    | cons hb hB =>
      exact .more hb hp (fun z => by rw [Subsingleton.elim z a]) (ih hB)

theorem ForcedBefore.lift_choice {q c N cap : ℕ} {M : Source q 1} {x : Fin N→Bool}
    {f : Fin q→Bool} {p u : Config q N} (h : ForcedBefore M x cap f p u) :
    ForcedBefore (TwoTrack.singleChoice M c) x cap f p u := by
  induction h with
  | nil hb => exact .nil hb
  | more hb hp hs _ ih => exact .more hb hp (fun z => by rw [singleChoice_step,hs]) ih

theorem ForcedBefore.link_left {q r c N cap : ℕ} {M : Source q c} {x : Fin N→Bool}
    {f : Fin q→Bool} {p u : Config q N} (h : ForcedBefore M x cap f p u)
    (K : Source r c) (g : Fin r→Bool) (next : Fin q→Fin r) :
    ForcedBefore (link M K f next) x cap (secondExit g) (mapConfig leftPC p) (mapConfig leftPC u) := by
  induction h with
  | nil hp => exact .nil (by simpa using hp)
  | more hb hp he _ ih =>
    exact .more (by simpa using hb) (exit_left_false ..)
      (fun a => by rw [link_first_step _ _ _ _ _ _ _ hp,he a]) ih

abbrev VirtualBoundedAccepts {q c N : ℕ} (M : Source q c) (x : Fin N→Bool) (cap : ℕ) (p : Config q N) : Prop :=
  ∃ as, BoundedTrace M x cap p as ∧ read (step M x) p as=none

private theorem initial_accepts_none {q c N cap : ℕ} (M : Source q c) (x : Fin N→Bool) (a : Fin c)
    {p : Config q N} (hp : head p≤cap)
    (h : VirtualBoundedAccepts M x cap (step M x p a)) :
    VirtualBoundedAccepts M x cap p := by
  obtain ⟨w,hT,hR⟩ := h
  exact ⟨a::w,.cons hp hT,hR⟩

theorem ForcedBefore.accepts_iff {q c N cap : ℕ} {M : Source q c} {x : Fin N→Bool}
    {f : Fin q→Bool} {p u : Config q N} (h : ForcedBefore M x cap f p u) (a : Fin c) :
    VirtualBoundedAccepts M x cap p ↔ VirtualBoundedAccepts M x cap u := by
  induction h with
  | nil => rfl
  | @more p q u hp hf he _ ih =>
    apply Iff.trans _ ih
    constructor
    · rintro ⟨w,hw,ha⟩
      cases w with
      | nil =>
        have hp0 : p=none := ha
        rw [hp0] at he
        have hq : q=none := (he a).symm
        exact ⟨[],.nil (by rw [hq]; exact Nat.zero_le _),hq⟩
      | cons b w =>
        cases hw with
        | cons _ ht =>
          rw [read_cons,he b] at ha
          rw [he b] at ht
          exact ⟨w,ht,ha⟩
    · rw [←he a]
      exact initial_accepts_none M x a hp

theorem ForcedBefore.all_traces {q c N cap : ℕ} {M : Source q c} {x : Fin N→Bool}
    {f : Fin q→Bool} {p u : Config q N} (h : ForcedBefore M x cap f p u)
    (hu : ∀ as, BoundedTrace M x cap u as) (as : List (Fin c)) : BoundedTrace M x cap p as := by
  induction h generalizing as with
  | nil => exact hu as
  | more hb _ he _ ih =>
    cases as with
    | nil => exact .nil hb
    | cons a as => exact .cons hb (by rw [he a]; exact ih hu as)

/-- Attach any continuation whose every prefix satisfies the same
work bound. Arbitrary choices made earlier than the handoff do not
change the deterministic callee's trace or its returned tape. -/
theorem link_deterministic_all_traces {q r c N cap : ℕ} (M : Source q 1) (K : Source r c)
    (exit : Fin q→Bool) (resume : Fin q→Fin r) (x : Fin N→Bool)
    {p u : Config q N} {as : List (Fin 1)}
    (hE : FirstExit M x exit p as u) (hB : BoundedTrace M x cap p as)
    (hK : ∀ ws, BoundedTrace K x cap (resumeConfig resume u) ws) (ws : List (Fin c)) :
    BoundedTrace (link (singleChoice M c) K exit resume) x cap (mapConfig leftPC p) ws := by
  have hF : ForcedBefore (TwoTrack.singleChoice M c) x cap exit p u := hE.forced_before hB
  have hF' := hF.link_left K (fun _ => false) resume
  apply hF'.all_traces _ ws
  intro xs
  have hU : head (mapConfig (leftPC (r:=r)) u)≤cap := by simpa using hF.final_bound
  cases xs with
  | nil => exact .nil hU
  | cons a xs =>
    refine .cons hU ?_
    rw [link_switch (singleChoice M c) K exit resume x u a hE.at_end]
    exact (link_second_trace_iff (singleChoice M c) K exit resume x _ _).mpr (hK xs)

end P11.Complexity.WorkTape.TwoTrack
