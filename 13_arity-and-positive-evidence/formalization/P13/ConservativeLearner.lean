import P13.OperatorTexts

/-! Lemma 3.11 in the edition of 28 December 2026. The conservative
learner recomputes only on a datum that its hypothesis does not generate.
There is no update at a repetition. The hypothesis is the grammar itself. -/
namespace P13.Conservative

open P11 P13.OperatorTexts
universe u v

variable {W : Type u} {H : Type v} [DecidableEq W]
variable (op : Finset W → H) (lang : H → Set W) (start : H)

open Classical in
/-- One step: store the datum, and recompute exactly on rejection. -/
noncomputable def step (q : Finset W × H) (w : W) : Finset W × H :=
  (insert w q.1, if w ∈ lang q.2 then q.2 else op (insert w q.1))

noncomputable def run (l : List W) : Finset W × H := l.foldl (step op lang) (∅, start)

/-- The learner of Section 3 for the operator `op`. -/
noncomputable def learner (l : List W) : H := (run op lang start l).2

@[simp] theorem run_append_one (l : List W) (w : W) :
    run op lang start (l ++ [w]) = step op lang (run op lang start l) w := by
  simp [run, List.foldl_append]

theorem run_seen (l : List W) : (run op lang start l).1 = l.toFinset := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih => ext x; simp [step, ih, or_comm]

/-- The invariant K ⊆ L(H) ⊆ L after every word. -/
theorem invariant {family : Set (Set W)} (hV : Valid op lang family)
    (h0 : lang start = ∅) {L : Set W} (hL : L ∈ family) (l : List W)
    (hl : ∀ w ∈ l, w ∈ L) :
    ((run op lang start l).1 : Set W) ⊆ lang (run op lang start l).2 ∧
      lang (run op lang start l).2 ⊆ L := by
  induction l using List.reverseRecOn with
  | nil => simp [run, h0]
  | append_singleton l a ih =>
    have ih := ih (fun w hw => hl w (by simp [hw]))
    have hsub : ((insert a (run op lang start l).1 : Finset W) : Set W) ⊆ L := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hl _ (by simp)
      · exact ih.2 (ih.1 hx)
    rw [run_append_one]
    by_cases ha : a ∈ lang (run op lang start l).2
    · simp only [step, ha, if_true]
      refine ⟨fun x hx => ?_, ih.2⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · exact ih.1 hx
    · simp only [step, ha, if_false]
      exact hV _ L hL hsub

/-- After the sample has appeared, a change makes the hypothesis exact and final. -/
theorem change_final {L : Set W} {F : Finset W} (hF : Characteristic op lang L F)
    (l : List W) (a : W) (hl : ∀ w ∈ l ++ [a], w ∈ L) (hS : F ⊆ (l ++ [a]).toFinset)
    (hne : learner op lang start (l ++ [a]) ≠ learner op lang start l) :
    lang (learner op lang start (l ++ [a])) = L ∧
      ∀ e : List W, (∀ w ∈ e, w ∈ L) →
        learner op lang start (l ++ [a] ++ e) = learner op lang start (l ++ [a]) := by
  have ha : a ∉ lang (run op lang start l).2 := by
    intro ha
    apply hne
    simp [learner, step, ha]
  have he : lang (learner op lang start (l ++ [a])) = L := by
    have h1 : learner op lang start (l ++ [a]) = op (l ++ [a]).toFinset := by
      rw [← run_seen op lang start]
      simp [learner, step, ha]
    rw [h1]
    exact hF.2 _ hS (fun x hx => hl x (List.mem_toFinset.mp hx))
  refine ⟨he, fun e => ?_⟩
  induction e using List.reverseRecOn with
  | nil => simp
  | append_singleton e b ih =>
    intro hb
    have ih := ih (fun w hw => hb w (by simp [hw]))
    have hbL : b ∈ lang (run op lang start (l ++ [a] ++ e)).2 := by
      change b ∈ lang (learner op lang start (l ++ [a] ++ e))
      rw [ih, he]
      exact hb b (by simp)
    rw [← List.append_assoc]
    change (run op lang start (l ++ [a] ++ e ++ [b])).2 = _
    rw [run_append_one]
    simp only [step, hbL, if_true]
    exact ih

/-- Lemma 3.11: the conservative learner identifies the target. -/
theorem identifies {family : Set (Set W)} (hV : Valid op lang family)
    (h0 : lang start = ∅) {L : Set W} (hL : L ∈ family) {F : Finset W}
    (hF : Characteristic op lang L F) :
    TxtExOn (learner op lang start) lang L := by
  intro t ht
  have hp (n : ℕ) : ∀ w ∈ textPrefix t n, w ∈ L := by
    intro w hw
    obtain ⟨i, _, hi⟩ := TextLearner.Machine.mem_prefix.mp hw
    exact (ht w).mpr ⟨i, hi⟩
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, F ⊆ (textPrefix t n).toFinset := by
    have key : ∀ G : Finset W, G ⊆ F → ∃ N, ∀ n ≥ N, G ⊆ (textPrefix t n).toFinset := by
      intro G
      induction G using Finset.induction_on with
      | empty => exact fun _ => ⟨0, fun _ _ => Finset.empty_subset _⟩
      | insert a G ha ih =>
        intro hG
        obtain ⟨i, hi⟩ := (ht a).mp (hF.1 (hG (Finset.mem_insert_self _ _)))
        obtain ⟨N, hN⟩ := ih (fun x hx => hG (Finset.mem_insert_of_mem hx))
        refine ⟨max N (i+1), fun n hn => Finset.insert_subset_iff.mpr ⟨?_, hN n (by omega)⟩⟩
        exact List.mem_toFinset.mpr (TextLearner.Machine.mem_prefix.mpr ⟨i, by omega, hi⟩)
    exact key F Finset.Subset.rfl
  by_cases hc : ∃ n ≥ N, learner op lang start (textPrefix t (n+1)) ≠
      learner op lang start (textPrefix t n)
  · obtain ⟨n, hn, hne⟩ := hc
    rw [TextLearner.Machine.prefix_succ] at hne
    have h := change_final op lang start hF (textPrefix t n) (t n)
      (by rw [← TextLearner.Machine.prefix_succ]; exact hp _)
      (by rw [← TextLearner.Machine.prefix_succ]; exact hN _ (by omega)) hne
    refine ⟨_, h.1, n+1, fun m hm => ?_⟩
    have hs : ∃ e : List W, (∀ w ∈ e, w ∈ L) ∧
        textPrefix t m = textPrefix t n ++ [t n] ++ e := by
      induction m, hm using Nat.le_induction with
      | base => exact ⟨[], by simp, by simp [TextLearner.Machine.prefix_succ]⟩
      | succ m hm ih =>
        obtain ⟨e, he, hh⟩ := ih
        refine ⟨e ++ [t m], ?_, by rw [TextLearner.Machine.prefix_succ, hh]; simp⟩
        intro w hw
        rcases List.mem_append.mp hw with h | h
        · exact he w h
        · rw [List.mem_singleton.mp h]
          exact (ht _).mpr ⟨m, rfl⟩
    obtain ⟨e, he, hh⟩ := hs
    rw [hh]
    exact h.2 e he
  · push_neg at hc
    have hconst : ∀ n ≥ N, learner op lang start (textPrefix t n) =
        learner op lang start (textPrefix t N) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ m hm ih => exact (hc m hm).trans ih
    refine ⟨_, Set.Subset.antisymm
      (invariant op lang start hV h0 hL _ (hp N)).2 ?_, N, hconst⟩
    intro x hx
    obtain ⟨i, hi⟩ := (ht x).mp hx
    have hm : x ∈ textPrefix t (max N (i+1)) :=
      TextLearner.Machine.mem_prefix.mpr ⟨i, by omega, hi⟩
    change x ∈ lang (learner op lang start (textPrefix t N))
    rw [← hconst (max N (i+1)) (le_max_left _ _)]
    apply (invariant op lang start hV h0 hL _ (hp _)).1
    rw [run_seen]
    simpa using hm

/-- Lemma 3.11, last sentence: once the sample has appeared, two different
changes of the grammar cannot occur. -/
theorem at_most_one_change {L : Set W} {F : Finset W} (hF : Characteristic op lang L F)
    {t : ℕ → W} (ht : IsText L t) {n m : ℕ} (hS : F ⊆ (textPrefix t n).toFinset)
    (hnm : n < m)
    (h1 : learner op lang start (textPrefix t (n+1)) ≠ learner op lang start (textPrefix t n)) :
    learner op lang start (textPrefix t (m+1)) = learner op lang start (textPrefix t m) := by
  have hp (n : ℕ) : ∀ w ∈ textPrefix t n, w ∈ L := by
    intro w hw
    obtain ⟨i, _, hi⟩ := TextLearner.Machine.mem_prefix.mp hw
    exact (ht w).mpr ⟨i, hi⟩
  rw [TextLearner.Machine.prefix_succ] at h1
  have h := change_final op lang start hF (textPrefix t n) (t n)
    (by rw [← TextLearner.Machine.prefix_succ]; exact hp _)
    (by
      rw [← TextLearner.Machine.prefix_succ]
      intro x hx
      obtain ⟨i, hi, hx⟩ := TextLearner.Machine.mem_prefix.mp (List.mem_toFinset.mp (hS hx))
      exact List.mem_toFinset.mpr (TextLearner.Machine.mem_prefix.mpr ⟨i, by omega, hx⟩)) h1
  have hs : ∀ k ≥ n+1, ∃ e : List W, (∀ w ∈ e, w ∈ L) ∧
      textPrefix t k = textPrefix t n ++ [t n] ++ e := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨[], by simp, by simp [TextLearner.Machine.prefix_succ]⟩
    | succ m hm ih =>
      obtain ⟨e, he, hh⟩ := ih
      refine ⟨e ++ [t m], ?_, by rw [TextLearner.Machine.prefix_succ, hh]; simp⟩
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact he w h
      · rw [List.mem_singleton.mp h]
        exact (ht _).mpr ⟨m, rfl⟩
  obtain ⟨e, he, hh⟩ := hs m hnm
  obtain ⟨e', he', hh'⟩ := hs (m+1) (by omega)
  rw [hh, hh', h.2 e he, h.2 e' he']

end P13.Conservative
