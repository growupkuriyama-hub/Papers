import P13.PhysicalFirstExitLink

/-! Link a bank routine on success only. A separate failure exit of
the left routine is preserved; it need not be recoded as a right exit. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack

def outcomeExit {q r : ℕ} (left : Fin q→Bool) (right : Fin r→Bool) (s : Fin (q+r)) : Bool :=
  match finSumFinEquiv.symm s with
  | .inl p => left p
  | .inr p => right p

theorem outcome_left {q r n : ℕ} (f : Fin q→Bool) (g : Fin r→Bool) (s : Config q n) :
    atExit (outcomeExit f g) (mapConfig leftPC s)=atExit f s := by
  rcases s with _|(_|⟨p,i,j,t⟩) <;> simp [atExit,mapConfig,leftPC,outcomeExit]

theorem outcome_right {q r n : ℕ} (f : Fin q→Bool) (g : Fin r→Bool) (s : Config r n) :
    atExit (outcomeExit f g) (mapConfig rightPC s)=atExit g s := by
  rcases s with _|(_|⟨p,i,j,t⟩) <;> simp [atExit,mapConfig,rightPC,outcomeExit]

theorem atExit_disj {q n : ℕ} (f g : Fin q→Bool) (s : Config q n) :
    atExit (fun p => f p || g p) s=(atExit f s || atExit g s) := by
  rcases s with _|(_|⟨p,i,j,t⟩) <;> rfl

theorem outcome_left_replay {q r c n B : ℕ} (M : Source q c) (N : Source r c)
    (f g : Fin q→Bool) (k : Fin r→Bool) (resume : Fin q→Fin r) (x : Fin n→Bool)
    {p z : Config q n} {as : List (Fin c)}
    (h : FirstExit M x (fun s => f s || g s) p as z)
    (hB : BoundedTrace M x B p as) (hz : atExit g z=true) :
    FirstExit (link M N f resume) x (outcomeExit g k) (mapConfig leftPC p) as (mapConfig leftPC z) ∧
      BoundedTrace (link M N f resume) x B (mapConfig leftPC p) as := by
  induction h with
  | @done p _ =>
    exact ⟨.done ((outcome_left g k p).trans hz),.nil (by
      cases hB with
      | nil hp => simpa only [head_mapConfig] using hp)⟩
  | @more p a ws z hp _ ih =>
    have h' := (atExit_disj f g p).symm.trans hp
    have hf := (Bool.or_eq_false_iff.mp h').1
    have hg := (Bool.or_eq_false_iff.mp h').2
    cases hB with
    | cons hP hTail =>
      obtain ⟨hE,hT⟩ := ih hTail hz
      refine ⟨.more ((outcome_left g k p).trans hg) ?_,.cons ?_ ?_⟩
      · rw [link_first_step M N f resume x p a hf]
        exact hE
      · simpa only [head_mapConfig] using hP
      · rw [link_first_step M N f resume x p a hf]
        exact hT

theorem outcome_right_tail {q r c n : ℕ} (M : Source q c) (N : Source r c)
    (f g : Fin q→Bool) (k : Fin r→Bool) (resume : Fin q→Fin r) (x : Fin n→Bool)
    {s u : Config r n} {bs : List (Fin c)} (h : FirstExit N x k s bs u) :
    FirstExit (link M N f resume) x (outcomeExit g k) (mapConfig rightPC s) bs (mapConfig rightPC u) := by
  induction h with
  | @done p hp => exact .done ((outcome_right g k p).trans hp)
  | @more p a ws z hp _ ih =>
    refine .more ((outcome_right g k p).trans hp) ?_
    rw [link_second_step]
    exact ih

theorem outcome_link_replay {q r c n B : ℕ} (M : Source q c) (N : Source r c)
    (f g : Fin q→Bool) (k : Fin r→Bool) (resume : Fin q→Fin r) (x : Fin n→Bool)
    {p z : Config q n} {u : Config r n} {as bs : List (Fin c)} (a : Fin c)
    (h : FirstExit M x (fun s => f s || g s) p as z)
    (hB : BoundedTrace M x B p as) (hf : atExit f z=true) (hg : atExit g z=false)
    (hRight : FirstExit N x k (resumeConfig resume z) bs u)
    (hBr : BoundedTrace N x B (resumeConfig resume z) bs) :
    FirstExit (link M N f resume) x (outcomeExit g k) (mapConfig leftPC p) (as++a::bs) (mapConfig rightPC u) ∧
      BoundedTrace (link M N f resume) x B (mapConfig leftPC p) (as++a::bs) := by
  induction h with
  | @done p _ =>
    cases hB with
    | nil hP =>
      refine ⟨.more ((outcome_left g k p).trans hg) ?_,.cons ?_ ?_⟩
      · rw [link_switch M N f resume x p a hf]
        exact outcome_right_tail M N f g k resume x hRight
      · simpa only [head_mapConfig] using hP
      · rw [link_switch M N f resume x p a hf]
        exact (link_second_trace_iff M N f resume x _ _).mpr hBr
  | @more p a' ws z hp _ ih =>
    have h' := (atExit_disj f g p).symm.trans hp
    have hf' := (Bool.or_eq_false_iff.mp h').1
    have hg' := (Bool.or_eq_false_iff.mp h').2
    cases hB with
    | cons hP hTail =>
      obtain ⟨hE,hT⟩ := ih hTail hf hg hRight hBr
      refine ⟨.more ((outcome_left g k p).trans hg') ?_,.cons ?_ ?_⟩
      · rw [link_first_step M N f resume x p a' hf']
        exact hE
      · simpa only [head_mapConfig] using hP
      · rw [link_first_step M N f resume x p a' hf']
        exact hT

end P13.Diagnostics.Indexed.PhysicalAdapter
