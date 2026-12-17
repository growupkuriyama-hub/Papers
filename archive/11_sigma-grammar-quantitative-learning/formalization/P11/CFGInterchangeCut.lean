import P11.CFGScaleFiller

/-! The balanced subtree selected in the interchange argument.
The marks here are physical starts of codes (not the sentinel
occurrences used to construct those codes). -/

namespace P11.FixedTyping.BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X Y : N}

def intervalMarks (marks : Finset ℕ) (off len : ℕ) : Finset ℕ :=
  marks.filter (fun i => off ≤ i ∧ i < off + len)

theorem intervalMarks_add (marks : Finset ℕ) (off u v : ℕ) :
    (intervalMarks marks off (u+v)).card =
      (intervalMarks marks off u).card+(intervalMarks marks (off+u) v).card := by
  have hu : intervalMarks marks off (u+v) =
      intervalMarks marks off u ∪ intervalMarks marks (off+u) v := by
    ext x
    simp only [intervalMarks,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨hx,hl,hh⟩
      by_cases h : x<off+u
      · exact Or.inl ⟨hx,hl,h⟩
      · exact Or.inr ⟨hx,by omega,by omega⟩
    · rintro (⟨hx,hl,hh⟩ | ⟨hx,hl,hh⟩) <;> exact ⟨hx,by omega,by omega⟩
  have hD : Disjoint (intervalMarks marks off u) (intervalMarks marks (off+u) v) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    simp only [intervalMarks,Finset.mem_filter] at hx hy
    omega
  rw [hu,Finset.card_union_of_disjoint hD]

namespace Parse

/-- Count code starts using only a terminal leaf's absolute offset. -/
def marksIn (s : Finset ℕ) : {X : N} → Parse G X → ℕ → ℕ
  | _, .leaf _, i => if i ∈ s then 1 else 0
  | _, .unit _ p, i => marksIn s p i
  | _, .fork _ p q, i => marksIn s p i + marksIn s q (i+p.yield.length)

theorem marksIn_interval (s : Finset ℕ) (p : Parse G X) (off : ℕ) :
    p.marksIn s off = (intervalMarks s off p.yield.length).card := by
  induction p generalizing off with
  | leaf =>
    change (if off∈s then 1 else 0) = (intervalMarks s off 1).card
    by_cases h : off∈s
    · have he : intervalMarks s off 1 = {off} := by
        ext x
        simp only [intervalMarks,Finset.mem_filter,Finset.mem_singleton]
        constructor
        · omega
        · rintro rfl
          exact ⟨h,by omega⟩
      simp [h,he]
    · have he : intervalMarks s off 1 = ∅ := by
        ext x
        simp only [intervalMarks,Finset.mem_filter,Finset.not_mem_empty,iff_false]
        intro hh
        have he : x=off := by omega
        exact h (he ▸ hh.1)
      simp [h,he]
  | unit _ _ ih => exact ih off
  | fork _ p q ih₁ ih₂ =>
    simp only [marksIn,Parse.yield,List.length_append,ih₁,ih₂,intervalMarks_add]

/-- Descend to the first subderivation carrying more than one third
and at most two thirds of the global mark count. Unit rules do
not change the count; the larger child of a binary node preserves
the strict lower bound whenever another descent is required. -/
theorem exists_balanced_context (s : Finset ℕ) (p : Parse G X) (off M : ℕ)
    (hM : 3≤M) (hh : M<3*p.marksIn s off) :
    ∃ (Y : N) (q : Parse G Y) (c : ParseContext G Y X),
      c.plug q=p ∧ M<3*q.marksIn s (off+c.prefixWord.length) ∧
      3*q.marksIn s (off+c.prefixWord.length)≤2*M := by
  induction p generalizing off with
  | @leaf X a h =>
    have hm : (Parse.leaf h).marksIn s off ≤ 1 := by
      simp only [marksIn]
      split <;> omega
    omega
  | @unit X Y hr q ih =>
    have hq : M<3*q.marksIn s off := hh
    obtain ⟨Z,t,C,he,hlo,hhi⟩ := ih off hq
    exact ⟨Z,t,.unit hr C,by simp [ParseContext.plug,he],hlo,hhi⟩
  | @fork X Y Z hr p q ih₁ ih₂ =>
    let l := p.marksIn s off
    let r := q.marksIn s (off+p.yield.length)
    change M<3*(l+r) at hh
    by_cases hn : 3*(l+r)≤2*M
    · refine ⟨X,.fork hr p q,.hole,rfl,?_ ,?_⟩
      · simpa only [ParseContext.prefixWord,List.length_nil,Nat.add_zero,marksIn] using hh
      · simpa only [ParseContext.prefixWord,List.length_nil,Nat.add_zero,marksIn] using hn
    · by_cases h : r≤l
      · have hp : M<3*l := by omega
        obtain ⟨Z,t,C,he,hlo,hhi⟩ := ih₁ off hp
        exact ⟨Z,t,.left hr C q,by simp [ParseContext.plug,he],hlo,hhi⟩
      · have hq : M<3*r := by omega
        obtain ⟨Z,t,C,he,hlo,hhi⟩ := ih₂ (off+p.yield.length) hq
        refine ⟨Z,t,.right hr p C,by simp [ParseContext.plug,he],?_ ,?_⟩
        · simpa only [ParseContext.prefixWord,List.length_append,Nat.add_assoc] using hlo
        · simpa only [ParseContext.prefixWord,List.length_append,Nat.add_assoc] using hhi

/-- Actual interchange cut for a parse whose word contains all
marked start positions. The interval is the exact literal
prefix/inside/suffix decomposition of the original derivation. -/
theorem balanced_interchange_cut (s : Finset ℕ) (p : Parse G X)
    (hS : 3≤s.card) (hf : ∀ i ∈ s, i<p.yield.length) :
    ∃ (Y : N) (q : Parse G Y) (c : ParseContext G Y X),
      c.plug q=p ∧ p.yield=c.prefixWord++q.yield++c.suffixWord ∧
      s.card<3*(intervalMarks s c.prefixWord.length q.yield.length).card ∧
      3*(intervalMarks s c.prefixWord.length q.yield.length).card≤2*s.card := by
  have hh : intervalMarks s 0 p.yield.length = s := by
    ext x
    refine ⟨fun hx => (Finset.mem_filter.mp hx).1,?_⟩
    intro hx
    exact Finset.mem_filter.mpr ⟨hx, by simpa using hf x hx⟩
  have hM : p.marksIn s 0=s.card := by rw [p.marksIn_interval,hh]
  obtain ⟨Y,q,c,he,hlo,hhi⟩ := p.exists_balanced_context s 0 s.card hS (by omega)
  simp only [Nat.zero_add,q.marksIn_interval] at hlo hhi
  refine ⟨Y,q,c,he,?_ ,hlo,hhi⟩
  rw [← he,c.plug_yield]

end Parse
end P11.FixedTyping.BinaryCFG
