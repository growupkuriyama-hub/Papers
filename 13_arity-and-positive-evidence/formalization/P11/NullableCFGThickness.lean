import P11.NullableBinaryCFG
import P11.CFGReachableTrim

/-! A shortest path to one terminal occurrence supplies a nonempty
yield even when the ordinary shortest yield of the original
nonterminal is empty. Only the path is required to keep a terminal;
every sibling can use an ordinary shortest derivation. -/

namespace P11.FixedTyping.NullableBinaryCFG

variable {N A : Type*} {G : NullableBinaryCFG N A}

def HasShort (G : NullableBinaryCFG N A) (T : ℕ) : Prop :=
  ∀ {X}, G.Parse X → ∃ q : G.Parse X, q.yield.length ≤ T

/-- One step on a path to a distinguished occurrence, with the
other child already completed if the rule is binary. -/
inductive Edge (G : NullableBinaryCFG N A) : N → N → Type _ where
  | unit {X Y} : G.single X Y → Edge G X Y
  | left {X Y Z} : G.pair X Y Z → G.Parse Z → Edge G X Y
  | right {X Y Z} : G.pair X Y Z → G.Parse Y → Edge G X Z

inductive Context (G : NullableBinaryCFG N A) (H : N) : N → Type _ where
  | hole : Context G H H
  | step {X Y} : Edge G X Y → Context G H Y → Context G H X

def Reach (G : NullableBinaryCFG N A) (X : N) : Prop :=
  ∃ Y ∈ G.initial, Nonempty (G.Context X Y)

namespace Context

variable {H X : N}

def depth : {X : N} → Context G H X → ℕ
  | _, .hole => 0
  | _, .step _ c => c.depth + 1

def path : {X : N} → Context G H X → List N
  | _, .hole => [H]
  | X, .step _ c => X :: c.path

theorem path_length (c : Context G H X) : c.path.length = c.depth + 1 := by
  induction c <;> simp [path, depth, *]

theorem truncate (c : Context G H X) {Y : N} (hy : Y ∈ c.path) :
    ∃ d : Context G H Y, d.depth ≤ c.depth := by
  induction c with
  | hole =>
    have he : Y = H := by simpa [path] using hy
    subst Y
    exact ⟨.hole, le_rfl⟩
  | step rule c ih =>
    rcases List.mem_cons.mp hy with e | h
    · subst Y
      exact ⟨.step rule c, le_rfl⟩
    · obtain ⟨d, hd⟩ := ih h
      exact ⟨d, hd.trans (Nat.le_succ _)⟩

theorem path_nodup (c : Context G H X)
    (hmin : ∀ d : Context G H X, c.depth ≤ d.depth) : c.path.Nodup := by
  induction c with
  | hole => simp [path]
  | step rule c ih =>
    rw [path, List.nodup_cons]
    refine ⟨?_, ih (fun d => Nat.le_of_succ_le_succ (hmin (.step rule d)))⟩
    intro hm
    obtain ⟨d, hd⟩ := c.truncate hm
    exact (Nat.not_succ_le_self _) ((hmin d).trans hd)

theorem exists_shortest_depth [Fintype N] (c : Context G H X) :
    ∃ d : Context G H X, d.depth + 1 ≤ Fintype.card N := by
  classical
  let D (n : ℕ) := ∃ d : Context G H X, d.depth = n
  have hD : ∃ n, D n := ⟨c.depth, c, rfl⟩
  obtain ⟨d, hd⟩ := Nat.find_spec hD
  have hmin (t : Context G H X) : d.depth ≤ t.depth :=
    hd.trans_le (Nat.find_min' hD ⟨t, rfl⟩)
  have hn := d.path_nodup hmin
  have hc := Finset.card_le_univ d.path.toFinset
  rw [List.toFinset_card_of_nodup hn, d.path_length] at hc
  exact ⟨d, hc⟩

/-- Eliminating an empty sibling merely contracts its binary step to
a unit step. The marked hole is never removed. -/
theorem toPositive (c : Context G H X) : Nonempty (G.positive.ParseContext H X) := by
  induction c with
  | hole => exact ⟨.hole⟩
  | step rule _ ih =>
    obtain ⟨d⟩ := ih
    cases rule with
    | unit h => exact ⟨.unit (.inl h) d⟩
    | left h p =>
      by_cases he : p.yield = []
      · exact ⟨.unit (.inr (.inl ⟨_, h, p, he⟩)) d⟩
      · obtain ⟨q, _⟩ := p.toPositive he
        exact ⟨.left h d q⟩
    | right h p =>
      by_cases he : p.yield = []
      · exact ⟨.unit (.inr (.inr ⟨_, h, p, he⟩)) d⟩
      · obtain ⟨q, _⟩ := p.toPositive he
        exact ⟨.right h q d⟩

/-- Keep the positive derivation at the hole and shorten all siblings
using the original (possibly empty) shortest-yield bound. -/
theorem shortPlug {T : ℕ} (c : Context G H X) (hs : G.HasShort T)
    (p : G.Parse H) (hp : p.yield ≠ []) :
    ∃ q : G.Parse X, q.yield ≠ [] ∧ q.yield.length ≤ p.yield.length + c.depth * T := by
  induction c with
  | hole => exact ⟨p, hp, by simp [depth]⟩
  | step rule c ih =>
    obtain ⟨q, hq, hl⟩ := ih
    cases rule with
    | unit h =>
      exact ⟨.unit h q, hq, hl.trans (by simp [depth, Nat.add_mul])⟩
    | left h r =>
      obtain ⟨r', hr⟩ := hs r
      refine ⟨.fork h q r', by simp [Parse.yield, hq], ?_⟩
      simp only [Parse.yield, List.length_append, depth, Nat.add_mul, Nat.one_mul]
      omega
    | right h r =>
      obtain ⟨r', hr⟩ := hs r
      refine ⟨.fork h r' q, by simp [Parse.yield, hq], ?_⟩
      simp only [Parse.yield, List.length_append, depth, Nat.add_mul, Nat.one_mul]
      omega

end Context

theorem Reach.toPositive {X : N} (h : G.Reach X) : G.positive.Reach X := by
  obtain ⟨Y, hY, ⟨c⟩⟩ := h
  exact ⟨Y, hY, c.toPositive⟩

/-- Extract a distinguished letter leaf of a nonempty parse. -/
theorem Parse.has_letter_path {X : N} (p : G.Parse X) (hp : p.yield ≠ []) :
    ∃ Y a, G.terminal Y a ∧ Nonempty (G.Context Y X) := by
  induction p with
  | empty _ => exact (hp rfl).elim
  | leaf h => exact ⟨_, _, h, ⟨.hole⟩⟩
  | unit h p ih =>
    obtain ⟨Y, a, ha, ⟨d⟩⟩ := ih hp
    exact ⟨Y, a, ha, ⟨.step (.unit h) d⟩⟩
  | fork h p q ihp ihq =>
    by_cases hp' : p.yield = []
    · have hq : q.yield ≠ [] := by
        intro he
        exact hp (by simp [Parse.yield, hp', he])
      obtain ⟨Y, a, ha, ⟨d⟩⟩ := ihq hq
      exact ⟨Y, a, ha, ⟨.step (.right h p) d⟩⟩
    · obtain ⟨Y, a, ha, ⟨d⟩⟩ := ihp hp'
      exact ⟨Y, a, ha, ⟨.step (.left h q) d⟩⟩

/-- For the already binary input, the positive thickness is at most
the nonterminal count times the maximum of one and the original
thickness. This bound does not depend on a typed shortest yield. -/
theorem positive_hasShort [Fintype N] {T : ℕ} (hs : G.HasShort T) :
    BinaryCFG.HasShort G.positive (Fintype.card N * max 1 T) := by
  intro X p
  obtain ⟨q, hq⟩ := positive_parse_lift p
  have hn : q.yield ≠ [] := hq.symm ▸ p.yield_ne_nil
  obtain ⟨Y, a, ha, ⟨c⟩⟩ := q.has_letter_path hn
  obtain ⟨d, hd⟩ := c.exists_shortest_depth
  obtain ⟨r, hr, hlen⟩ := d.shortPlug hs (.leaf ha) (by simp [Parse.yield])
  obtain ⟨r', hr'⟩ := r.toPositive hr
  refine ⟨r', ?_⟩
  rw [hr']
  calc
    _ ≤ 1 + d.depth * T := hlen
    _ ≤ (d.depth + 1) * max 1 T := by
      rw [Nat.add_mul, Nat.one_mul]
      exact (Nat.add_le_add (le_max_left _ _) (Nat.mul_le_mul_left _ (le_max_right _ _))).trans_eq
        (Nat.add_comm _ _)
    _ ≤ _ := Nat.mul_le_mul_right _ hd

end P11.FixedTyping.NullableBinaryCFG
