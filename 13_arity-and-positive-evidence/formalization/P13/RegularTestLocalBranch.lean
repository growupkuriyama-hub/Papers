import P13.RegularTestGraph

namespace P13.RegularTestGraph
variable {Q A : Type} (step : Q → A → Q)

/-- The other three marks on a square vertex. Each is constant on a
square SCC, so the final scan can check the two outgoing labels at the
current vertex without storing a further flag for each SCC. -/
def admissible (accept : Q → Bool) (i : Q) (r : Q × Q) : Prop :=
  reaches step i r.1 ∧ separates step accept r.1 r.2 ∧
    (∃ w, stays step r.2 w ∧ run step r.1 w = run step r.2 w)

theorem admissible_transport (accept : Q → Bool) (i : Q) {r s : Q × Q}
    (h : sameSCC (pairStep step) r s) :
    admissible step accept i r → admissible step accept i s := by
  intro ha
  obtain ⟨p,q⟩ := r
  obtain ⟨p',q'⟩ := s
  obtain ⟨u, hu⟩ := h.1
  obtain ⟨v, hv⟩ := h.2
  rw [pair_run, Prod.mk.injEq] at hu hv
  obtain ⟨hp, hs, hd⟩ := ha
  obtain ⟨w, hw₁, hw₂⟩ := hs
  have hn : p ≠ q := by
    rintro rfl
    rw [hw₁] at hw₂
    contradiction
  have hn' : p' ≠ q' := by
    intro h
    exact hn (hv.1.symm.trans ((congrArg (fun x => run step x v) h).trans hv.2))
  obtain ⟨z, hz, hz₁, hz₂⟩ := (reset_iff_restricted_diagonal step hn).2 hd
  refine ⟨reaches_trans step hp ⟨u, hu.1⟩, ⟨v ++ w, ?_, ?_⟩, ?_⟩
  · simpa [hv.1] using hw₁
  · simpa [hv.2] using hw₂
  · apply (reset_iff_restricted_diagonal step hn').1
    refine ⟨v ++ z ++ u, ?_, ?_, ?_⟩
    · intro e
      exact hz ((List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp e).1).2)
    · simp [hv.1, hz₁, hu.2]
    · simp [hv.2, hz₂, hu.2]

def branchHere (r : Q) : Prop :=
  ∃ a b, a ≠ b ∧ reaches step (step r a) r ∧ reaches step (step r b) r

theorem exists_branch_here (accept : Q → Bool) (i : Q) :
    (∃ r, admissible step accept i r ∧ hasInternalBranch (pairStep step) r) ↔
    (∃ r, admissible step accept i r ∧ branchHere (pairStep step) r) := by
  constructor
  · rintro ⟨r, hr, x, a, b, hne, hx, ha, hb⟩
    have hax : reaches (pairStep step) x (pairStep step x a) := ⟨[a], rfl⟩
    have hbx : reaches (pairStep step) x (pairStep step x b) := ⟨[b], rfl⟩
    exact ⟨x, admissible_transport step accept i
      ⟨hx, reaches_trans _ hax ha⟩ hr, a, b, hne,
      reaches_trans _ ha hx, reaches_trans _ hb hx⟩
  · rintro ⟨r, hr, a, b, hne, ha, hb⟩
    exact ⟨r, hr, r, a, b, hne, reaches_refl _ r, ha, hb⟩

/-- Final scan once the three vertex mark tables and square SCC labels
are available. Each candidate scans its labels once. -/
def scan (roots : List (Q × Q)) (alphabet : List A)
    (marked : Q × Q → Bool) (component : Q × Q → Nat) : Bool :=
  roots.any fun r => marked r &&
    decide (2 ≤ (alphabet.filter fun a =>
      decide (component (pairStep step r a) = component r)).length)

private theorem two_distinct {L : List A} (h : L.Nodup) :
    2 ≤ L.length ↔ ∃ a ∈ L, ∃ b ∈ L, a ≠ b := by
  cases L with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b t =>
      refine ⟨fun _ => ⟨a, by simp, b, by simp, ?_⟩, fun _ => by simp⟩
      intro e
      exact (List.nodup_cons.mp h).1 (e.symm ▸ List.mem_cons_self ..)

theorem scan_correct (accept : Q → Bool) (i : Q)
    (roots : List (Q × Q)) (alphabet : List A)
    (hroots : ∀ r, r ∈ roots) (hall : ∀ a, a ∈ alphabet) (hn : alphabet.Nodup)
    (marked : Q × Q → Bool) (component : Q × Q → Nat)
    (hm : ∀ r, marked r = true ↔ admissible step accept i r)
    (hc : ∀ r s, component r = component s ↔ sameSCC (pairStep step) r s) :
    scan step roots alphabet marked component = true ↔
      ∃ r, admissible step accept i r ∧ hasInternalBranch (pairStep step) r := by
  rw [exists_branch_here]
  have edge (r : Q × Q) (a : A) :
      component (pairStep step r a) = component r ↔
        reaches (pairStep step) (pairStep step r a) r :=
    (hc _ _).trans ⟨And.left, fun k => ⟨k, ⟨[a], rfl⟩⟩⟩
  have branches (r : Q × Q) :
      2 ≤ (alphabet.filter fun a => decide (component (pairStep step r a) = component r)).length ↔
        branchHere (pairStep step) r := by
    rw [two_distinct (hn.filter _)]
    simp [List.mem_filter, hall, edge, branchHere, and_assoc]
    exact ⟨fun ⟨a, ha, b, hb, hn⟩ => ⟨a, b, hn, ha, hb⟩,
      fun ⟨a, b, hn, ha, hb⟩ => ⟨a, ha, b, hb, hn⟩⟩
  simp [scan, List.any_eq_true, hm, branches, hroots]

end P13.RegularTestGraph
