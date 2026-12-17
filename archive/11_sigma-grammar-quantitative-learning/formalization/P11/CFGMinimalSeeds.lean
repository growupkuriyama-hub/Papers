import P11.CFGSeedDensity
import P11.CFGMarkCompile

/-! Realize the numeric minimal-mark count as an antichain of
actual occurrences in the original parse. Every selected occurrence
is a marked subtree with no mark below its root. -/

namespace P11.FixedTyping.BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X : N}

namespace Mark

theorem selected_pos {p : Parse G X} (m : Mark G p) : 0 < m.selected.length := by
  induction m <;> simp [selected, *]
  omega

end Mark

namespace Parse

private def rootMark (f : MarkTest G) (p : Parse G X) : Option (Mark G p) :=
  if f p then some (.atRoot p p) else none

def minimalMarks (f : MarkTest G) : {X : N} → (p : Parse G X) → Option (Mark G p)
  | _, .leaf h => rootMark f (.leaf h)
  | _, .unit h q =>
    match minimalMarks f q with
    | some m => some (.unit m)
    | none => rootMark f (.unit h q)
  | _, .fork h q r =>
    match minimalMarks f q, minimalMarks f r with
    | some m, some n => some (.both m n)
    | some m, none => some (.left m)
    | none, some n => some (.right n)
    | none, none => rootMark f (.fork h q r)

theorem minimalMarks_count (f : MarkTest G) (p : Parse G X) :
    ((p.minimalMarks f).map (fun m => m.selected.length)).getD 0 = p.seedCount f := by
  induction p with
  | leaf h => cases hf : f (.leaf h) <;> simp [minimalMarks, rootMark, seedCount, Mark.selected, hf]
  | unit h q ih =>
    cases hq : q.minimalMarks f with
    | none =>
      have hz := ih.symm
      simp only [hq, Option.map_none, Option.getD_none] at hz
      cases hf : f (.unit h q) <;>
        simp [minimalMarks, rootMark, seedCount, Mark.selected,hq,hz,hf]
    | some m =>
      have hp := m.selected_pos
      cases hf : f (.unit h q) <;> simp_all [minimalMarks, seedCount, Mark.selected]
      omega
  | fork h q r ihq ihr =>
    cases hq : q.minimalMarks f with
    | none =>
      cases hr : r.minimalMarks f with
      | none =>
        have hq0 := ihq.symm
        have hr0 := ihr.symm
        simp only [hq, hr, Option.map_none, Option.getD_none] at hq0 hr0
        cases hf : f (.fork h q r) <;>
          simp [minimalMarks, rootMark, seedCount, Mark.selected,hq,hr,hq0,hr0,hf]
      | some n =>
        have hn := n.selected_pos
        cases hf : f (.fork h q r) <;> simp_all [minimalMarks, seedCount, Mark.selected]
        omega
    | some m =>
      have hm := m.selected_pos
      cases hr : r.minimalMarks f with
      | none =>
        cases hf : f (.fork h q r) <;> simp_all [minimalMarks, seedCount, Mark.selected]
        omega
      | some n =>
        have hn := n.selected_pos
        cases hf : f (.fork h q r) <;> simp_all [minimalMarks, seedCount, Mark.selected]
        omega

theorem minimalMarks_none_iff (f : MarkTest G) (p : Parse G X) :
    p.minimalMarks f = none ↔ p.seedCount f = 0 := by
  have hc := p.minimalMarks_count f
  cases h : p.minimalMarks f with
  | none => simp_all
  | some m =>
    have hm := m.selected_pos
    simp_all
    omega

def belowCount (f : MarkTest G) : {X : N} → Parse G X → ℕ
  | _, .leaf _ => 0
  | _, .unit _ q => q.seedCount f
  | _, .fork _ q r => q.seedCount f + r.seedCount f

private theorem rootMark_spec (f : MarkTest G) (p : Parse G X)
    (h0 : p.belowCount f = 0) {m : Mark G p} (h : rootMark f p = some m) :
    ∀ s ∈ m.selected, f s.2.before = true ∧ s.2.before.belowCount f = 0 := by
  cases hf : f p
  · simp [rootMark,hf] at h
  · simp only [rootMark,hf,if_true,Option.some.injEq] at h
    subst m
    intro s hs
    have he := List.mem_singleton.mp hs
    subst s
    exact ⟨hf,h0⟩

theorem minimalMarks_minimal (f : MarkTest G) (p : Parse G X)
    {m : Mark G p} (hm : p.minimalMarks f = some m) :
    ∀ s ∈ m.selected, f s.2.before = true ∧ s.2.before.belowCount f = 0 := by
  induction p with
  | leaf h => exact rootMark_spec f (.leaf h) rfl hm
  | unit h q ih =>
    cases hq : q.minimalMarks f with
    | none =>
      have hc := (q.minimalMarks_none_iff f).mp hq
      apply rootMark_spec f (.unit h q) hc
      simpa only [minimalMarks,hq] using hm
    | some n =>
      simp only [minimalMarks, hq, Option.some.injEq] at hm
      subst m
      exact ih hq
  | fork h q r ihq ihr =>
    cases hq : q.minimalMarks f with
    | none =>
      cases hr : r.minimalMarks f with
      | none =>
        have hq0 := (q.minimalMarks_none_iff f).mp hq
        have hr0 := (r.minimalMarks_none_iff f).mp hr
        apply rootMark_spec f (.fork h q r) (by simp [belowCount,hq0,hr0])
        simpa only [minimalMarks,hq,hr] using hm
      | some v =>
        simp only [minimalMarks, hq, hr, Option.some.injEq] at hm
        subst m
        exact ihr hr
    | some u =>
      cases hr : r.minimalMarks f with
      | none =>
        simp only [minimalMarks, hq, hr, Option.some.injEq] at hm
        subst m
        exact ihq hq
      | some v =>
        simp only [minimalMarks, hq, hr, Option.some.injEq] at hm
        subst m
        intro s hs
        exact (List.mem_append.mp hs).elim (ihq hq s) (ihr hr s)

/-- The count obtained in the density proof is the size of a
concrete disjoint set of occurrences. -/
theorem exists_minimal_marks (f : MarkTest G) (p : Parse G X) (hp : 0 < p.seedCount f) :
    ∃ m : Mark G p, m.selected.length = p.seedCount f ∧
      ∀ s ∈ m.selected, f s.2.before = true ∧ s.2.before.belowCount f = 0 := by
  cases hm : p.minimalMarks f with
  | none =>
    have hh := (p.minimalMarks_none_iff f).mp hm
    omega
  | some m =>
    refine ⟨m,?_,p.minimalMarks_minimal f hm⟩
    · simpa only [hm, Option.map_some, Option.getD_some] using p.minimalMarks_count f

end Parse

end P11.FixedTyping.BinaryCFG
