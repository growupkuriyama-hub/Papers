import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Basic

/-! Short labelled paths without assuming a shortest-path routine correct. -/
namespace P11.FixedTyping.Cayley

variable {A Q : Type*}

def run (step : Q → A → Q) (p : Q) : List A → Q
  | [] => p
  | a :: w => run step (step p a) w

@[simp] theorem run_nil (step : Q → A → Q) (p : Q) : run step p [] = p := rfl
@[simp] theorem run_cons (step : Q → A → Q) (p : Q) (a : A) (w : List A) :
    run step p (a :: w) = run step (step p a) w := rfl

theorem run_append (step : Q → A → Q) (p : Q) (x y : List A) :
    run step p (x ++ y) = run step (run step p x) y := by
  induction x generalizing p with
  | nil => rfl
  | cons _ _ ih => exact ih _

def trace (step : Q → A → Q) (p : Q) : List A → List Q
  | [] => [p]
  | a :: w => p :: trace step (step p a) w

theorem trace_length (step : Q → A → Q) (p : Q) (w : List A) :
    (trace step p w).length = w.length + 1 := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => simp [trace, ih]

theorem trace_subset (step : Q → A → Q) (T : Set Q)
    (h : ∀ p ∈ T, ∀ a, step p a ∈ T) (p : Q) (hp : p ∈ T) (w : List A) :
    ∀ q ∈ trace step p w, q ∈ T := by
  induction w generalizing p with
  | nil => simpa [trace] using hp
  | cons a w ih =>
    intro q hq
    rcases List.mem_cons.mp hq with he | he
    · exact he.symm ▸ hp
    · exact ih _ (h p hp a) _ he

private theorem suffix_from_trace (step : Q → A → Q) (p : Q) (w : List A)
    {q : Q} (hq : q ∈ trace step p w) :
    ∃ v, v.length ≤ w.length ∧ run step q v = run step p w := by
  induction w generalizing p with
  | nil =>
    have he : q = p := by simpa [trace] using hq
    subst q
    exact ⟨[], le_rfl, rfl⟩
  | cons a w ih =>
    rcases List.mem_cons.mp hq with he | he
    · subst q
      exact ⟨a :: w, le_rfl, rfl⟩
    · obtain ⟨v, hl, hr⟩ := ih (step p a) he
      exact ⟨v, hl.trans (Nat.le_succ _), hr⟩

private theorem trace_nodup_of_shortest (step : Q → A → Q) (p : Q) (w : List A)
    (min : ∀ v, run step p v = run step p w → w.length ≤ v.length) :
    (trace step p w).Nodup := by
  induction w generalizing p with
  | nil => simp [trace]
  | cons a w ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro hc
      obtain ⟨v, hl, hr⟩ := suffix_from_trace step (step p a) w hc
      have hh := min v hr
      simp only [List.length_cons] at hh
      omega
    · apply ih
      intro v hv
      have hh := min (a :: v) hv
      simpa only [List.length_cons, Nat.succ_le_succ_iff] using hh

/-- A reachable state has a shortest witness whose trace is simple. -/
theorem exists_simple (step : Q → A → Q) {p q : Q}
    (h : ∃ w, run step p w = q) :
    ∃ w, run step p w = q ∧ (trace step p w).Nodup := by
  classical
  have hn : ∃ n, ∃ w, run step p w = q ∧ (w : List A).length = n := by
    obtain ⟨w, hw⟩ := h
    exact ⟨w.length, w, hw, rfl⟩
  obtain ⟨w, hw, hl⟩ := Nat.find_spec hn
  refine ⟨w, hw, trace_nodup_of_shortest step p w ?_⟩
  intro v hv
  exact hl.trans_le (Nat.find_min' hn ⟨v, hv.trans hw, rfl⟩)

theorem simple_length_le [Fintype Q] (step : Q → A → Q) (p : Q) (w : List A)
    (h : (trace step p w).Nodup) : w.length + 1 ≤ Fintype.card Q := by
  classical
  rw [← trace_length step p w, ← List.toFinset_card_of_nodup h]
  exact Finset.card_le_univ _

theorem simple_length_le_subset [DecidableEq Q] (step : Q → A → Q)
    (p : Q) (w : List A) (h : (trace step p w).Nodup)
    (T : Finset Q) (hT : ∀ q ∈ trace step p w, q ∈ T) :
    w.length + 1 ≤ T.card := by
  rw [← trace_length step p w, ← List.toFinset_card_of_nodup h]
  exact Finset.card_le_card fun _ hx => hT _ (List.mem_toFinset.mp hx)

end P11.FixedTyping.Cayley
