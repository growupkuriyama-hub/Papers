import P13.PhysicalCounting.VirtualPreparedClosure
import P13.PhysicalCounting.VirtualDriverCapacity
import P13.PhysicalCounting.TwoTrackDeterministicCall
import P13.PhysicalWriterLink

/-! Attach a deterministic blank initializer to a prepared
nondeterministic writer without losing the bounds on failed or
partial physical branches. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.WriteOnlyOutput TwoTrack.CommandLoop

def silentBoot {q : ℕ} (M : Source q 1) (c : ℕ) : SourceWriter q c :=
  ⟨singleChoice M c,fun _ _ _ _ => none⟩

theorem silent_boot_output {q c N : ℕ} (M : Source q 1) (x : Fin N→Bool)
    (p : Config q N) (as : List (Fin c)) :
    emission (TwoTrack.step (silentBoot M c).machine x) ((silentBoot M c).outputAt x) p as=[] := by
  induction as generalizing p with
  | nil => rfl
  | cons a as ih =>
    have h : (silentBoot M c).outputAt x p a=none := by rcases p with _|(_|_) <;> rfl
    simp only [emission,h,Option.toList_none,List.nil_append,ih]

theorem bounded_link_after_forced {q r c N cap : ℕ} (M : Source q c) (B : Source r c)
    (exit : Fin q→Bool) (target : Fin q→Fin r) (x : Fin N→Bool)
    {p u : Config q N} {as : List (Fin c)} (hE : FirstExit M x exit p as u)
    (hB : BoundedTrace M x cap p as) (hBlind : ∀ p a b, TwoTrack.step M x p a=TwoTrack.step M x p b)
    (hTail : ∀ bs, BoundedTrace B x cap (resumeConfig target u) bs)
    (bs : List (Fin c)) :
    BoundedTrace (link M B exit target) x cap (mapConfig leftPC p) bs := by
  by_cases he : bs.length≤as.length
  · obtain ⟨hF,hS,_⟩ := forced_prefix hE hB hBlind bs he
    exact hF.link_trace M B exit target x hS
  · let front := bs.take as.length
    let rest := bs.drop as.length
    have hLen : front.length=as.length := by simp [front,Nat.min_eq_left (by omega : as.length≤bs.length)]
    have hTogether : front++rest=bs := List.take_append_drop ..
    obtain ⟨hf,hS,hLast⟩ := forced_prefix hE hB hBlind front hLen.le
    rw [hLast hLen] at hf
    have hFront := hf.link_trace M B exit target x hS
    cases hRest : rest with
    | nil => exact (by simpa [hRest] using hTogether : front=bs) ▸ hFront
    | cons a tail =>
      rw [←hTogether,hRest]
      refine hFront.append ?_
      rw [link_before_replay M B exit target x hf]
      apply BoundedTrace.cons
      · rw [←link_before_replay M B exit target x hf]
        exact last_head hFront
      · rw [link_switch M B exit target x u a hE.at_end]
        exact (link_second_trace_iff M B exit target x _ _).mpr (hTail tail)

def bootedWriter {q r c : ℕ} (M : Source q 1) (exit : Fin q→Bool) (B : SourceWriter r c) : SourceWriter (q+r) c :=
  linkWriter (silentBoot M c) B exit (fun _=>B.machine.initial)

theorem attach_source_contract {q r c N cap : ℕ} (M : Source q 1) (exit : Fin q→Bool)
    (B : SourceWriter r c) (x : Fin N→Bool) (a : Fin c) (targets : List Bool→Prop)
    {p u : Config q N} {as : List (Fin 1)}
    (hE : FirstExit M x exit p as u) (hB : BoundedTrace M x cap p as)
    (hRest : SourceContract B x cap (resumeConfig (fun _ : Fin q => B.machine.initial) u) targets) :
    SourceContract (bootedWriter M exit B) x cap (mapConfig leftPC p) targets := by
  let M' := singleChoice M c
  let f : Fin q→Fin r := fun _ => B.machine.initial
  obtain ⟨hF,hBound⟩ := hE.singleChoice hB a
  have hBlind : ∀ p (a b : Fin c),TwoTrack.step M' x p a=TwoTrack.step M' x p b := by
    intro p a b
    simp only [M',singleChoice_step]
  refine ⟨bounded_link_after_forced M' B.machine exit f x hF hBound hBlind hRest.1,?_,?_⟩
  · rintro ⟨ws,hAcc⟩
    obtain ⟨s,hS⟩ | ⟨z,as,a',w,hStart,hP,hW,hWAcc⟩ :=
      (link_virtual_bounded_accepts_cases M' B.machine exit f x p (k:=cap)).mp ⟨ws,
        bounded_link_after_forced M' B.machine exit f x hF hBound hBlind hRest.1 ws,hAcc⟩
    · exact (hF.before_not_accepted hBlind hS.1 rfl).elim
    · have hz := hStart.same_result hBlind hF
      exact hRest.2.1 ⟨w,by rwa [hz] at hWAcc⟩
  · intro out hOut
    obtain ⟨w,hW,hO⟩ := hRest.2.2 out hOut
    let v := List.replicate as.length a
    have hA : read (TwoTrack.step (bootedWriter M exit B).machine x) (mapConfig leftPC p) (v++a::w)=none := by
      change read (TwoTrack.step (link M' B.machine exit f) x) (mapConfig leftPC p) (v++a::w)=none
      rw [read_append,link_first_replay M' B.machine exit f x hF,read_cons,
        link_switch M' B.machine exit f x u a hF.at_end,link_second_replay,hW]
      rfl
    have hEmission := linked_emission (silentBoot M c) B exit f x hF a w
    rw [silent_boot_output,List.nil_append,hO] at hEmission
    exact ⟨v++a::w,hA,hEmission⟩

end P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
