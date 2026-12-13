import Mathlib.Data.Finset.Card

namespace P11
namespace Saturation

universe u
variable {A : Type u} [DecidableEq A]

/-- A finite chart rule: first component is the conclusion, second is its
    set of premises. Repeated occurrences of a premise do not change
    derivability. Nullary rules have an empty premise set. -/
abbrev Clause (A : Type u) := A × Finset A

variable (R : Finset (Clause A))

inductive Derivable : A → Prop
  | rule (r : Clause A) : r ∈ R → (∀ x ∈ r.2, Derivable x) → Derivable r.1

def next (s : Finset A) : Finset A := s ∪ (R.filter (fun r => r.2 ⊆ s)).image Prod.fst

theorem mem_next {s : Finset A} {x : A} :
    x ∈ next R s ↔ x ∈ s ∨ ∃ r ∈ R, r.2 ⊆ s ∧ r.1 = x := by
  simp only [next, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  exact or_congr_right ⟨fun ⟨r, ⟨hr, hs⟩, he⟩ => ⟨r, hr, hs, he⟩,
    fun ⟨r, hr, hs, he⟩ => ⟨r, ⟨hr, hs⟩, he⟩⟩

theorem next_contains (s : Finset A) : s ⊆ next R s :=
  fun _ hx => (mem_next R).mpr (Or.inl hx)

theorem next_sound {s : Finset A} (hs : ∀ x ∈ s, Derivable R x) :
    ∀ x ∈ next R s, Derivable R x := by
  intro x hx
  rcases (mem_next R).mp hx with h | ⟨r, hr, hin, rfl⟩
  · exact hs x h
  · exact .rule r hr (fun y hy => hs y (hin hy))

theorem next_bound {U s : Finset A} (hR : ∀ r ∈ R, r.1 ∈ U)
    (hs : s ⊆ U) : next R s ⊆ U := by
  intro x hx
  rcases (mem_next R).mp hx with h | ⟨r, hr, _, rfl⟩
  · exact hs h
  · exact hR r hr

def closeFrom : Nat → Finset A → Finset A
  | 0, s => s
  | n + 1, s => if next R s = s then s else closeFrom n (next R s)

theorem close_sound (n : Nat) (s : Finset A) (hs : ∀ x ∈ s, Derivable R x) :
    ∀ x ∈ closeFrom R n s, Derivable R x := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    rw [closeFrom]
    split
    · exact hs
    · exact ih _ (next_sound R hs)

theorem close_fixed {U : Finset A} (hR : ∀ r ∈ R, r.1 ∈ U)
    (n : Nat) {s : Finset A} (hs : s ⊆ U) (hn : U.card ≤ s.card + n) :
    next R (closeFrom R n s) = closeFrom R n s := by
  induction n generalizing s with
  | zero =>
    have hu := Finset.eq_of_subset_of_card_le hs (by simpa using hn)
    simp only [closeFrom]
    apply Finset.Subset.antisymm _ (next_contains R s)
    rw [hu]
    exact next_bound R hR (Finset.Subset.rfl : U ⊆ U)
  | succ n ih =>
    rw [closeFrom]
    split
    · assumption
    · rename_i he
      have hl : s.card < (next R s).card := by
        apply Finset.card_lt_card
        exact Finset.ssubset_iff_subset_ne.mpr ⟨next_contains R s, Ne.symm he⟩
      exact ih (next_bound R hR hs) (by omega)

theorem fixed_complete {s : Finset A} (hs : next R s = s) {x : A} (hx : Derivable R x) :
    x ∈ s := by
  induction hx with
  | rule r hr _ ih => exact hs ▸ (mem_next R).mpr (Or.inr ⟨r, hr, fun _ => ih _, rfl⟩)

def chart (U : Finset A) : Finset A := closeFrom R U.card ∅

theorem chart_spec (U : Finset A) (hR : ∀ r ∈ R, r.1 ∈ U) (x : A) :
    x ∈ chart R U ↔ Derivable R x := by
  constructor
  · exact close_sound R U.card ∅ (fun _ hx => False.elim (Finset.not_mem_empty _ hx)) x
  · exact fixed_complete R (close_fixed R hR _ (Finset.empty_subset U) (by simp))

def accepts (U finals : Finset A) : Bool := decide ((chart R U ∩ finals).Nonempty)

theorem accepts_spec (U finals : Finset A) (hR : ∀ r ∈ R, r.1 ∈ U) :
    accepts R U finals = true ↔ ∃ x ∈ finals, Derivable R x := by
  simp only [accepts, decide_eq_true_eq, Finset.Nonempty, Finset.mem_inter, chart_spec R U hR]
  exact ⟨fun ⟨x, hx, hf⟩ => ⟨x, hf, hx⟩, fun ⟨x, hf, hx⟩ => ⟨x, hx, hf⟩⟩

end Saturation
end P11
