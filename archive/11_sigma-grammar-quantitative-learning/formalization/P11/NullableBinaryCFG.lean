import P11.BinaryCFG
import P11.PositiveTyping

/-! Eliminate empty rules without losing nonempty yields at *any*
nonterminal. Nullability is stated initially by derivability, so
there is no assumption on unit cycles or on a chosen nullable table. -/

namespace P11.FixedTyping

structure NullableBinaryCFG (N A : Type*) extends BinaryCFG N A where
  empty : N → Prop

namespace NullableBinaryCFG

open FreeMonoid

variable {N A : Type*} {G : NullableBinaryCFG N A}

inductive Parse (G : NullableBinaryCFG N A) : N → Type _ where
  | empty {X} : G.empty X → Parse G X
  | leaf {X a} : G.terminal X a → Parse G X
  | unit {X Y} : G.single X Y → Parse G Y → Parse G X
  | fork {X Y Z} : G.pair X Y Z → Parse G Y → Parse G Z → Parse G X

def Parse.yield : {X : N} → Parse G X → List A
  | _, .empty _ => []
  | _, .leaf (a := a) _ => [a]
  | _, .unit _ p => p.yield
  | _, .fork _ p q => p.yield ++ q.yield

def lang (G : NullableBinaryCFG N A) : Set (FreeMonoid A) :=
  {w | ∃ X ∈ G.initial, ∃ p : G.Parse X, ofList p.yield = w}

def Nullable (G : NullableBinaryCFG N A) (X : N) : Prop :=
  ∃ p : G.Parse X, p.yield = []

/-- Retain each old nonempty rule. A binary rule contributes a new
unit rule for each nullable side, including both when both sides
are nullable. An empty terminal yield is kept apart. -/
def positive (G : NullableBinaryCFG N A) : BinaryCFG N A where
  initial := G.initial
  terminal := G.terminal
  pair := G.pair
  single X Y := G.single X Y ∨
    (∃ Z, G.pair X Y Z ∧ G.Nullable Z) ∨
    (∃ Z, G.pair X Z Y ∧ G.Nullable Z)

theorem Parse.toPositive {X : N} (p : G.Parse X) (hp : p.yield ≠ []) :
    ∃ q : G.positive.Parse X, q.yield = p.yield := by
  induction p with
  | empty h => exact (hp rfl).elim
  | leaf h => exact ⟨.leaf h, rfl⟩
  | unit h p ih =>
    obtain ⟨q, hq⟩ := ih hp
    exact ⟨.unit (.inl h) q, hq⟩
  | fork h p q ihp ihq =>
    by_cases hp0 : p.yield = []
    · have hq0 : q.yield ≠ [] := by
        intro hq0
        exact hp (by simp [Parse.yield, hp0, hq0])
      obtain ⟨q', hq⟩ := ihq hq0
      exact ⟨.unit (.inr (.inr ⟨_, h, p, hp0⟩)) q',
        by simpa [BinaryCFG.Parse.yield, Parse.yield, hp0] using hq⟩
    · obtain ⟨p', hpp⟩ := ihp hp0
      by_cases hq0 : q.yield = []
      · exact ⟨.unit (.inr (.inl ⟨_, h, q, hq0⟩)) p',
          by simpa [BinaryCFG.Parse.yield, Parse.yield, hq0] using hpp⟩
      · obtain ⟨q', hqq⟩ := ihq hq0
        exact ⟨.fork h p' q', by simp [BinaryCFG.Parse.yield, Parse.yield, hpp, hqq]⟩

theorem positive_parse_lift {X : N} (p : G.positive.Parse X) :
    ∃ q : G.Parse X, q.yield = p.yield := by
  induction p with
  | leaf h => exact ⟨.leaf h, rfl⟩
  | unit h _ ih =>
    obtain ⟨q, hq⟩ := ih
    rcases h with h | ⟨_, h, p, hp⟩ | ⟨_, h, p, hp⟩
    · exact ⟨.unit h q, hq⟩
    · exact ⟨.fork h q p, by simpa [Parse.yield, BinaryCFG.Parse.yield, hp] using hq⟩
    · exact ⟨.fork h p q, by simpa [Parse.yield, BinaryCFG.Parse.yield, hp] using hq⟩
  | fork h p q ihp ihq =>
    obtain ⟨p', hp⟩ := ihp
    obtain ⟨q', hq⟩ := ihq
    exact ⟨.fork h p' q', by simp [Parse.yield, BinaryCFG.Parse.yield, hp, hq]⟩

theorem positive_yield_iff {X : N} {w : List A} :
    (∃ p : G.positive.Parse X, p.yield = w) ↔
      (∃ p : G.Parse X, p.yield = w) ∧ w ≠ [] := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨positive_parse_lift p, p.yield_ne_nil⟩
  · rintro ⟨⟨p, rfl⟩, hp⟩
    exact p.toPositive hp

theorem positive_lang_iff {w : FreeMonoid A} :
    w ∈ G.positive.lang ↔ w ∈ G.lang ∧ w ≠ 1 := by
  constructor
  · rintro ⟨X, hX, p, rfl⟩
    obtain ⟨q, hq⟩ := positive_parse_lift p
    refine ⟨⟨X, hX, q, by rw [hq]⟩, ?_⟩
    exact fun h => p.yield_ne_nil (congrArg FreeMonoid.toList h)
  · rintro ⟨⟨X, hX, p, rfl⟩, h⟩
    obtain ⟨q, hq⟩ := p.toPositive (fun he => h (by rw [he]; rfl))
    exact ⟨X, hX, q, by rw [hq]⟩

private theorem nonempty_in_context {w : FreeMonoid A} (hw : w ≠ 1)
    (u v : FreeMonoid A) : u * w * v ≠ 1 := by
  intro h
  have hl := congrArg FreeMonoid.length h
  simp only [FreeMonoid.length_mul, FreeMonoid.length_one] at hl
  exact hw (FreeMonoid.length_eq_zero.mp (by omega))

theorem positive_wordSubst {S : Type*} [Semigroup S] {s : PosWord A →ₙ* S}
    (h : PositiveWordSubst G.lang s) : PositiveWordSubst G.positive.lang s := by
  intro x y ht hh l r
  obtain ⟨l₀, r₀, hl₀, hr₀⟩ := hh
  have hs := h ht ⟨l₀, r₀, (positive_lang_iff.mp hl₀).1, (positive_lang_iff.mp hr₀).1⟩ l r
  rw [positive_lang_iff, positive_lang_iff]
  exact ⟨fun hx => ⟨hs.mp hx.1, nonempty_in_context y.property l r⟩,
    fun hy => ⟨hs.mpr hy.1, nonempty_in_context x.property l r⟩⟩

theorem positive_dist_iff {x y : FreeMonoid A} (hx : x ≠ 1) (hy : y ≠ 1) :
    WordDist G.positive.lang x y ↔ WordDist G.lang x y := by
  constructor <;> intro h l r <;> have h' := h l r
  · rw [positive_lang_iff, positive_lang_iff] at h'
    exact ⟨fun hl => (h'.mp ⟨hl, nonempty_in_context hx l r⟩).1,
      fun hr => (h'.mpr ⟨hr, nonempty_in_context hy l r⟩).1⟩
  · rw [positive_lang_iff, positive_lang_iff]
    exact ⟨fun hl => ⟨h'.mp hl.1, nonempty_in_context hy l r⟩,
      fun hr => ⟨h'.mpr hr.1, nonempty_in_context hx l r⟩⟩

end NullableBinaryCFG
end P11.FixedTyping
