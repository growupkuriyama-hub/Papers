import P11.CFGSentinelPlan

/-! Extract the independently replaceable frontier from actual
nonempty antichains of selected occurrences. No canonical parse is
needed for this structural step. -/

namespace P11.FixedTyping.BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A}

/-- Mark a nonempty antichain in a given derivation, with a
same-label sentinel alternative at each selected occurrence. -/
inductive Mark (G : BinaryCFG N A) : {X : N} → Parse G X → Type _ where
  | atRoot {X} (p : Parse G X) (replacement : Parse G X) : Mark G p
  | unit {X Y} {h : G.single X Y} {p : Parse G Y} :
      Mark G p → Mark G (.unit h p)
  | left {X Y Z} {h : G.pair X Y Z} {p : Parse G Y} {q : Parse G Z} :
      Mark G p → Mark G (.fork h p q)
  | right {X Y Z} {h : G.pair X Y Z} {p : Parse G Y} {q : Parse G Z} :
      Mark G q → Mark G (.fork h p q)
  | both {X Y Z} {h : G.pair X Y Z} {p : Parse G Y} {q : Parse G Z} :
      Mark G p → Mark G q → Mark G (.fork h p q)

/-- Ordinary thickness bounds the length of some same-label
derivation, not its type, and is only needed at productive labels. -/
def HasShort (G : BinaryCFG N A) (T : ℕ) : Prop :=
  ∀ {X}, Parse G X → ∃ q : Parse G X, q.yield.length ≤ T

abbrev ShortChoice (G : BinaryCFG N A) (T : ℕ) :=
  ∀ {X}, Parse G X → {q : Parse G X // q.yield.length ≤ T}

noncomputable def chooseShort {T : ℕ} (h : HasShort G T) : ShortChoice G T :=
  fun p => ⟨Classical.choose (h p),Classical.choose_spec (h p)⟩

namespace Mark

variable {T : ℕ}

def compile (short : ShortChoice G T) : {X : N} → {p : Parse G X} → Mark G p → Plan G X
  | _, _, .atRoot p q => .seed ⟨p,q⟩
  | _, _, .unit (h := h) m => .unit h (compile short m)
  | _, _, .left (h := h) (q := q) m => .left h (compile short m) ⟨q,(short q).val⟩
  | _, _, .right (h := h) (p := p) m => .right h ⟨p,(short p).val⟩ (compile short m)
  | _, _, .both (h := h) m n => .both h (compile short m) (compile short n)

theorem compile_original (short : ShortChoice G T) {X : N} {p : Parse G X} (m : Mark G p) :
    (m.compile short).original = p := by
  induction m <;> simp [compile, Plan.original, *]

def selected : {X : N} → {p : Parse G X} → Mark G p → List (Slot G)
  | X, _, .atRoot p q => [⟨X,⟨p,q⟩⟩]
  | _, _, .unit m => m.selected
  | _, _, .left m => m.selected
  | _, _, .right m => m.selected
  | _, _, .both m n => m.selected ++ n.selected

theorem compile_selected (short : ShortChoice G T) {X : N} {p : Parse G X} (m : Mark G p) :
    (m.compile short).layout.first :: (m.compile short).layout.middle.map Prod.snd = m.selected := by
  induction m with
  | atRoot => rfl
  | unit _ ih => exact ih
  | left _ ih => exact ih
  | right _ ih => exact ih
  | both _ _ ih₁ ih₂ =>
    simp only [compile, Plan.layout, selected, List.map_append, List.map_cons]
    rw [← ih₁, ← ih₂, List.cons_append]

theorem gap_slots_short (short : ShortChoice G T) {X : N} {p : Parse G X} (m : Mark G p) :
    (∀ s ∈ (m.compile short).layout.front, (s.word true).length ≤ T) ∧
    (∀ s ∈ (m.compile short).layout.back, (s.word true).length ≤ T) ∧
    ∀ g ∈ (m.compile short).layout.middle, ∀ s ∈ g.1, (s.word true).length ≤ T := by
  induction m with
  | atRoot => simp [compile, Plan.layout]
  | unit _ ih => exact ih
  | @left X Y Z h p q m ih =>
    obtain ⟨hl,hr,hm⟩ := ih
    refine ⟨hl, ?_, hm⟩
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hr s hs
    · have he := List.mem_singleton.mp hs
      rw [he]
      exact (short q).property
  | @right X Y Z h p q m ih =>
    obtain ⟨hl,hr,hm⟩ := ih
    refine ⟨?_,hr,hm⟩
    intro s hs
    rcases List.mem_cons.mp hs with hs | hs
    · rw [hs]
      exact (short p).property
    · exact hl s hs
  | both m n ih₁ ih₂ =>
    obtain ⟨hl,hr,hm⟩ := ih₁
    obtain ⟨kl,kr,km⟩ := ih₂
    refine ⟨hl,kr,?_⟩
    intro g hg s hs
    rcases List.mem_append.mp hg with hg | hg
    · exact hm g hg s hs
    · rcases List.mem_cons.mp hg with hg | hg
      · rw [hg] at hs
        exact (List.mem_append.mp hs).elim (hr s) (kl s)
      · exact km g hg s hs

/-- Shorten each internal gap to at most two extreme paths' worth
of ordinary short yields, with no change at other gaps. -/
theorem gap_short_bound (short : ShortChoice G T) {X : N} {p : Parse G X}
    (m : Mark G p) {g : List (Slot G) × Slot G}
    (hg : g ∈ (m.compile short).layout.middle) :
    (Layout.gapWord g.1 true).length ≤ 2*p.height*T := by
  have hl := Layout.gapWord_length_le _ ((gap_slots_short short m).2.2 g hg)
  have hb := (Plan.fringe_bound (m.compile short)).2.2 g hg
  rw [compile_original] at hb
  exact hl.trans (Nat.mul_le_mul_right T hb)

end Mark

end P11.FixedTyping.BinaryCFG
