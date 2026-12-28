import P13.PrintedExamples

/-! The two example grammars of Sections 2.2 and 3.2 are trim and have rule thickness O(n), while the
sentence w_n^*# and the yield a^{2ⁿ} are exponentially long. -/
namespace P13.Printed

open Finset P13.General

namespace Shorter

/-- Every D_j has a yield of length one. -/
theorem short_yield (n : ℕ) (j : Fin (n+1)) : ∃ w : List Bool, w.length = 1 ∧ Der (G n) (some j) [w] := by
  by_cases h : j.val = 0
  · obtain rfl : j = 0 := Fin.ext h
    refine ⟨[false], rfl, ?_⟩
    have := Der.node (G := G n) (.leaf) (fun _ => []) fun i hi => absurd hi (Nat.not_lt_zero i)
    simpa [Rule.eval, spell] using this
  · refine ⟨[true], rfl, ?_⟩
    have := Der.node (G := G n) (.short j (Nat.pos_of_ne_zero h)) (fun _ => [])
      fun i hi => absurd hi (Nat.not_lt_zero i)
    simpa [Rule.eval, spell] using this

/-- The words around D_j can have total length n - j. -/
theorem short_context (n : ℕ) : ∀ (k : ℕ) (hk : k ≤ n),
    ∃ vs, Ctx (G n) (some ⟨n - k, by omega⟩) vs ∧ total vs ≤ k
  | 0, _ => by
    have hr : (none, ⟨1, fun _ => some (Fin.last n), [[Sum.inr (0, 0)]]⟩) ∈ (G n).rules := R.top
    refine ⟨_, Ctx.step (G := G n) .root hr (i := 0) Nat.one_pos (fun _ => [])
      fun j hj h0 => absurd (Nat.lt_one_iff.mp hj) h0, ?_⟩
    rw [total_down hr Nat.one_pos rfl fun j hj h0 => absurd (Nat.lt_one_iff.mp hj) h0]
    simp [total, letters]
  | k+1, hk => by
    obtain ⟨vs, h1, h2⟩ := short_context n k (by omega)
    obtain ⟨w, hw, hd⟩ := short_yield n ⟨n - (k+1), by omega⟩
    have hr : (some ⟨n - k, by omega⟩, ⟨2, fun _ => some ⟨n - (k+1), by omega⟩,
        [[Sum.inr (0, 0), Sum.inr (1, 0)]]⟩) ∈ (G n).rules :=
      R.pair ⟨n - k, by omega⟩ ⟨n - (k+1), by omega⟩ (by simp only; omega)
    refine ⟨_, Ctx.step (G := G n) h1 hr (i := 0) Nat.zero_lt_two (fun _ => [w]) fun j _ _ => hd, ?_⟩
    rw [total_down hr Nat.zero_lt_two h1.length fun j _ _ => hd.length]
    have e : (range 2).erase 0 = {1} := by decide
    simp only [e, sum_singleton]
    simp [total, letters, hw] at h2 ⊢
    omega

theorem context_of (n : ℕ) (j : Fin (n+1)) : ∃ vs, Ctx (G n) (some j) vs ∧ total vs ≤ n - j.val := by
  have hj := j.isLt
  have := short_context n (n - j.val) (by omega)
  have e : (⟨n - (n - j.val), by omega⟩ : Fin (n+1)) = j := Fin.ext (by simp only; omega)
  rwa [e] at this

theorem trim (n : ℕ) : Trim (G n) := by
  constructor
  · rintro (_ | j)
    · exact ⟨_, .root⟩
    · obtain ⟨vs, h, _⟩ := context_of n j; exact ⟨vs, h⟩
  · rintro (_ | j)
    · have := all_words n
      exact ⟨[[]], show [] ∈ lang (G n) by rw [this]; trivial⟩
    · obtain ⟨w, _, h⟩ := short_yield n j; exact ⟨_, h⟩

/-- The rule thickness is at most n+2. -/
theorem thickness (n : ℕ) : ThickLE (G n) (n+2) := by
  refine ⟨by omega, ?_⟩
  rintro X r (_ | x | _ | _ | ⟨i, j, h⟩ | ⟨i, h⟩)
  · exact ⟨_, fun _ => [], .root, fun i hi => absurd hi (Nat.not_lt_zero i),
      by simp [Rule.eval, spell, fill]⟩
  · refine ⟨_, fun _ => [[]], .root, fun i _ => ?_, by simp [Rule.eval, spell, fill, comp]⟩
    have := all_words n
    exact show [] ∈ lang (G n) by rw [this]; trivial
  · obtain ⟨w, hw, hd⟩ := short_yield n (Fin.last n)
    exact ⟨_, fun _ => [w], .root, fun i _ => hd, by simp [Rule.eval, spell, fill, comp, hw]⟩
  · obtain ⟨vs, h1, h2⟩ := context_of n 0
    refine ⟨vs, fun _ => [], h1, fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
    rw [length_fill (by rw [h1.length]; rfl)]
    simp [Rule.eval, spell, total] at h2 ⊢; omega
  · obtain ⟨vs, h1, h2⟩ := context_of n i
    obtain ⟨w, hw, hd⟩ := short_yield n j
    refine ⟨vs, fun _ => [w], h1, fun i _ => hd, ?_⟩
    rw [length_fill (by rw [h1.length]; rfl)]
    simp [Rule.eval, spell, total, comp, hw] at h2 ⊢; omega
  · obtain ⟨vs, h1, h2⟩ := context_of n i
    refine ⟨vs, fun _ => [], h1, fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
    rw [length_fill (by rw [h1.length]; rfl)]
    simp [Rule.eval, spell, total] at h2 ⊢; omega

end Shorter

namespace EmptyParts

open P13.Lower P13.Lower.SourceParser

/-- Every A_j has the yield (⌈^j a ⌉^j, b^j), of total length 3j+1. -/
theorem short_yield (n : ℕ) : ∀ (k : ℕ) (hk : k < n+1),
    ∃ y, Der (G n) (some ⟨k, hk⟩) y ∧ total y = 3*k+1
  | 0, hk => by
    have := Der.node (G := G n) (.leaf) (fun _ => []) fun i hi => absurd hi (Nat.not_lt_zero i)
    exact ⟨_, this, by simp [Rule.eval, spell, total]⟩
  | k+1, hk => by
    obtain ⟨y, h1, h2⟩ := short_yield n k (by omega)
    have hr : (some ⟨k+1, hk⟩, _) ∈ (G n).rules := R.reduced ⟨k+1, hk⟩ ⟨k, by omega⟩ rfl
    refine ⟨_, Der.node (G := G n) hr (fun _ => y) fun i _ => h1, ?_⟩
    rw [total_eval hr fun i _ => h1.length]
    simp [letters, h2]; omega

theorem short_context (n : ℕ) : ∀ (k : ℕ) (hk : k ≤ n),
    ∃ vs, Ctx (G n) (some ⟨n - k, by omega⟩) vs ∧ total vs ≤ 3*k+1
  | 0, _ => by
    have hr : (none, _) ∈ (G n).rules := R.top
    refine ⟨_, Ctx.step (G := G n) .root hr (i := 0) Nat.one_pos (fun _ => [])
      fun j hj h0 => absurd (Nat.lt_one_iff.mp hj) h0, ?_⟩
    rw [total_down hr Nat.one_pos rfl fun j hj h0 => absurd (Nat.lt_one_iff.mp hj) h0]
    simp [total, letters]
  | k+1, hk => by
    obtain ⟨vs, h1, h2⟩ := short_context n k (by omega)
    have hr : (some ⟨n - k, by omega⟩, _) ∈ (G n).rules :=
      R.reduced ⟨n - k, by omega⟩ ⟨n - (k+1), by omega⟩ (by simp only; omega)
    refine ⟨_, Ctx.step (G := G n) h1 hr (i := 0) Nat.one_pos (fun _ => [])
      fun j hj h0 => absurd (Nat.lt_one_iff.mp hj) h0, ?_⟩
    rw [total_down hr Nat.one_pos h1.length fun j hj h0 => absurd (Nat.lt_one_iff.mp hj) h0]
    simp [letters]; omega

theorem context_of (n : ℕ) (j : Fin (n+1)) :
    ∃ vs, Ctx (G n) (some j) vs ∧ total vs ≤ 3*(n - j.val)+1 := by
  have hj := j.isLt
  have := short_context n (n - j.val) (by omega)
  have e : (⟨n - (n - j.val), by omega⟩ : Fin (n+1)) = j := Fin.ext (by simp only; omega)
  rwa [e] at this

theorem trim (n : ℕ) : Trim (G n) := by
  constructor
  · rintro (_ | j)
    · exact ⟨_, .root⟩
    · obtain ⟨vs, h, _⟩ := context_of n j; exact ⟨vs, h⟩
  · rintro (_ | j)
    · obtain ⟨y, h, _⟩ := short_yield n n (by omega)
      exact ⟨_, Der.node (G := G n) (.top) (fun _ => y) fun i _ => h⟩
    · obtain ⟨y, h, _⟩ := short_yield n j.val j.isLt; exact ⟨_, h⟩

/-- The rule thickness is at most 6n+4, although w_n^*# has length 3·2ⁿ-1. -/
theorem thickness (n : ℕ) : ThickLE (G n) (6*n+4) := by
  refine ⟨by omega, ?_⟩
  -- the length of a sentence with a given rule, words around and yields
  have key : ∀ {X r vs} {ys : ℕ → Tup L}, (hr : (X, r) ∈ (G n).rules) → Ctx (G n) X vs →
      (hk : ∀ i < r.rank, Der (G n) (r.child i) (ys i)) →
      total vs + (letters r.body.flatten + ∑ i ∈ range r.rank, total (ys i)) ≤ 6*n+4 →
      ∃ vs ys, Ctx (G n) X vs ∧ (∀ i < r.rank, Der (G n) (r.child i) (ys i)) ∧
        (fill vs (r.eval ys)).length ≤ 6*n+4 := by
    intro X r vs ys hr hv hk h
    refine ⟨vs, ys, hv, hk, ?_⟩
    rw [length_fill (by rw [hv.length, (Der.node hr ys hk).length]),
      total_eval hr fun i hi => (hk i hi).length]
    exact h
  rintro X r (_ | ⟨i, j, h⟩ | ⟨i, j, h⟩ | _)
  · obtain ⟨vs, h1, h2⟩ := context_of n 0
    refine key (ys := fun _ => []) R.leaf h1 (fun i hi => absurd hi (Nat.not_lt_zero i)) ?_
    simp [letters] at h2 ⊢; omega
  · obtain ⟨vs, h1, h2⟩ := context_of n i
    obtain ⟨y, h3, h4⟩ := short_yield n j.val j.isLt
    refine key (ys := fun _ => y) (R.full i j h) h1 (fun _ _ => h3) ?_
    have := i.isLt
    simp [letters, h4]; omega
  · obtain ⟨vs, h1, h2⟩ := context_of n i
    obtain ⟨y, h3, h4⟩ := short_yield n j.val j.isLt
    refine key (ys := fun _ => y) (R.reduced i j h) h1 (fun _ _ => h3) ?_
    have := i.isLt
    simp [letters, h4]; omega
  · obtain ⟨y, h3, h4⟩ := short_yield n n (by omega)
    refine key (ys := fun _ => y) R.top .root (fun _ _ => h3) ?_
    have h5 : total ([[], []] : Tup L) = 0 := rfl
    simp [letters, h4, h5]; omega

end EmptyParts

end P13.Printed
