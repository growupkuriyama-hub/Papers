import P11.SemigroupLevelBoundary

/-! The labelled-graph part of the transition diagnostic. Reachability
is given its path semantics, without assuming an SCC algorithm or
discarding parallel transitions with different letter labels. -/

namespace P11.FixedTyping.LabelledGraph

variable {V A : Type*}

/-- Read left to right from the given vertex. -/
def read (step : V → A → V) (p : V) (w : List A) : V := w.foldl step p

@[simp] theorem read_nil (step : V → A → V) (p : V) : read step p [] = p := rfl

@[simp] theorem read_cons (step : V → A → V) (p : V) (a : A) (w : List A) :
    read step p (a :: w) = read step (step p a) w := rfl

theorem read_append (step : V → A → V) (p : V) (u v : List A) :
    read step p (u ++ v) = read step (read step p u) v :=
  List.foldl_append

def Reach (step : V → A → V) (p q : V) : Prop := ∃ w, read step p w = q

theorem Reach.trans {step : V → A → V} {p q r : V}
    (hp : Reach step p q) (hq : Reach step q r) : Reach step p r := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hq
  exact ⟨u ++ v, by rw [read_append, hu, hv]⟩

/-- Distinct labels are essential: the two target vertices need not differ. -/
def InternalBranch (step : V → A → V) (p : V) : Prop :=
  ∃ a b : A, a ≠ b ∧ Reach step (step p a) p ∧ Reach step (step p b) p

def DistinctEqualLengthReturns (step : V → A → V) (p : V) : Prop :=
  ∃ u v : List A, u ≠ v ∧ u.length = v.length ∧ read step p u = p ∧ read step p v = p

private theorem first_difference {u v : List A} (hlen : u.length = v.length)
    (hne : u ≠ v) :
    ∃ pref a b tail₁ tail₂, a ≠ b ∧
      u = pref ++ a :: tail₁ ∧ v = pref ++ b :: tail₂ := by
  induction u generalizing v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp hlen.symm
    exact (hne hv.symm).elim
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      by_cases hab : a = b
      · subst b
        have hlen' : as.length = bs.length := Nat.succ.inj hlen
        obtain ⟨pref, c, d, cs, ds, hcd, hc, hd⟩ :=
          ih hlen' (fun h => hne (congrArg (List.cons a) h))
        exact ⟨a :: pref, c, d, cs, ds, hcd,
          congrArg (List.cons a) hc, congrArg (List.cons a) hd⟩
      · exact ⟨[], a, b, as, bs, hab, rfl, rfl⟩

/-- Two return words give a branching vertex mutually reachable with
the original vertex. The returning suffix is followed by the common
prefix to witness an internal edge, not merely an outgoing edge. -/
theorem DistinctEqualLengthReturns.exists_internalBranch
    {step : V → A → V} {p : V} (h : DistinctEqualLengthReturns step p) :
    ∃ q, Reach step p q ∧ Reach step q p ∧ InternalBranch step q := by
  obtain ⟨u, v, hne, hlen, hu, hv⟩ := h
  obtain ⟨pref, a, b, as, bs, hab, rfl, rfl⟩ := first_difference hlen hne
  let q := read step p pref
  have ha : read step (step q a) as = p := by simpa only [read_append, read_cons] using hu
  have hb : read step (step q b) bs = p := by simpa only [read_append, read_cons] using hv
  refine ⟨q, ⟨pref, rfl⟩, ⟨a :: as, ha⟩, a, b, hab, ?_, ?_⟩
  · exact ⟨as ++ pref, by rw [read_append, ha]⟩
  · exact ⟨bs ++ pref, by rw [read_append, hb]⟩

/-- The two return paths can be concatenated in opposite orders.
Their initial labels certify that the words are distinct even if all
their visited vertices coincide. -/
theorem InternalBranch.distinctEqualLengthReturns
    {step : V → A → V} {p : V} (h : InternalBranch step p) :
    DistinctEqualLengthReturns step p := by
  obtain ⟨a, b, hne, ⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  let x := a :: u
  let y := b :: v
  have hx : read step p x = p := hu
  have hy : read step p y = p := hv
  exact ⟨x ++ y, y ++ x, fun h => hne (List.cons.inj h).1,
    by rw [List.length_append, List.length_append, Nat.add_comm],
    by rw [read_append, hx, hy], by rw [read_append, hy, hx]⟩

variable {Q : Type*}

def pairStep (step : Q → A → Q) (p : Q × Q) (a : A) : Q × Q :=
  (step p.1 a, step p.2 a)

theorem read_pairStep (step : Q → A → Q) (p : Q × Q) (w : List A) :
    read (pairStep step) p w = (read step p.1 w, read step p.2 w) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => exact ih (pairStep step p a)

/-- A pair witness must be off the diagonal and able to reach it. -/
def Mergeable (step : Q → A → Q) (p : Q × Q) : Prop :=
  p.1 ≠ p.2 ∧ ∃ z : Q, Reach (pairStep step) p (z, z)

theorem Mergeable.of_mutually_reachable {step : Q → A → Q} {p q : Q × Q}
    (h : Mergeable step p) (hp : Reach (pairStep step) q p) :
    Mergeable step q := by
  obtain ⟨hne, z, hz⟩ := h
  refine ⟨?_, z, hp.trans hz⟩
  intro heq
  obtain ⟨w, hw⟩ := hp
  rw [read_pairStep] at hw
  exact hne ((congrArg Prod.fst hw).symm.trans
    ((congrArg (fun x => read step x w) heq).trans (congrArg Prod.snd hw)))

/-- The exact graph predicate used by the manuscript: on the pair
graph, an off-diagonal mergeable pair has two distinct equal-length
return words somewhere iff a mergeable component has two distinct
internal letter labels at one vertex. -/
theorem pair_returns_iff_internalBranch (step : Q → A → Q) :
    (∃ p, Mergeable step p ∧ DistinctEqualLengthReturns (pairStep step) p) ↔
    (∃ q, Mergeable step q ∧ InternalBranch (pairStep step) q) := by
  refine ⟨?_, fun ⟨q, hq, hb⟩ => ⟨q, hq, hb.distinctEqualLengthReturns⟩⟩
  rintro ⟨p, hp, hr⟩
  obtain ⟨q, _, hqp, hb⟩ := hr.exists_internalBranch
  exact ⟨q, hp.of_mutually_reachable hqp, hb⟩

end P11.FixedTyping.LabelledGraph
