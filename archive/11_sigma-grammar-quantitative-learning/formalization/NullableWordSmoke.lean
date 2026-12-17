import P11

namespace P11.FixedTyping.NullableWordSmoke

open FreeMonoid NullableBinaryCFG

/-- Both children of the first binary rule are nullable. There is
also a two-label unit cycle and an unproductive self unit. -/
private def t : RuleTable (Fin 4) Unit where
  initial := {0}
  empty := {1}
  letter := {(2, ())}
  unit := {(1, 2), (2, 1), (3, 3)}
  pair := {(0, 1, 2), (0, 3, 3)}

example : (0 : Fin 4) ∈ t.nullableTable := by decide
example : (2 : Fin 4) ∈ t.nullableTable := by decide
example : (3 : Fin 4) ∉ t.nullableTable := by decide
example : ((0, 1) : Fin 4 × Fin 4) ∈ t.positiveUnits := by decide
example : ((0, 2) : Fin 4 × Fin 4) ∈ t.positiveUnits := by decide
example : ((0, 3) : Fin 4 × Fin 4) ∉ t.positiveUnits := by decide

example : (1 : FreeMonoid Unit) ∈ t.raw.lang := by
  obtain ⟨p, hp⟩ := (t.nullableTable_spec 0).mp (by decide)
  exact ⟨0, by change (0 : Fin 4) ∈ t.initial; decide, p, by rw [hp]; rfl⟩

example : (1 : FreeMonoid Unit) ∉ t.positiveCFG.lang := by
  rw [t.positiveCFG_eq]
  exact fun h => (positive_lang_iff.mp h).2 rfl

example : of () ∈ t.positiveCFG.lang := by
  let p : t.positiveCFG.Parse 0 := .unit (Y := 2)
    (by change ((0, 2) : Fin 4 × Fin 4) ∈ t.positiveUnits; decide)
    (.leaf (a := ()) (by change ((2, ()) : Fin 4 × Unit) ∈ t.letter; decide))
  exact ⟨0, by change (0 : Fin 4) ∈ t.initial; decide, p, rfl⟩

local instance : Semigroup Bool where
  mul := (· && ·)
  mul_assoc := Bool.and_assoc

private def s : PosWord Bool →ₙ* Bool := typingOfLetters (fun _ => true) false
local instance : DecidableEq (FreeMonoid Bool) := fun a b =>
  if h : a.toList = b.toList then isTrue (FreeMonoid.toList.injective h)
  else isFalse (fun e => h (congrArg FreeMonoid.toList e))

private def data : Finset (FreeMonoid Bool) := {of true, of false}
private def L : Set (FreeMonoid Bool) := {w | w.length = 1}

private theorem one_letter_subst : PositiveWordSubst L s := by
  rintro x y _ ⟨l, r, hx, hy⟩ p q
  change (l*x.val*r).length = 1 at hx
  change (l*y.val*r).length = 1 at hy
  change (p*x.val*q).length = 1 ↔ (p*y.val*q).length = 1
  simp only [length_mul] at *
  omega

private theorem data_sub : (data : Set (FreeMonoid Bool)) ⊆ L := by
  intro w hw
  have h : w = of true ∨ w = of false := by simpa [data] using hw
  rcases h with rfl | rfl <;> rfl

/-- The empty word occurs as a factor (and receives a literal
rule), but it is not an initial datum and cannot become a sentence. -/
example : DirectWordRec.Factor (data : Set (FreeMonoid Bool)) 1 :=
  ⟨1, of true, by change of true ∈ data; decide⟩

example : (1 : FreeMonoid Bool) ∉
    (DirectWordRec.grammar (extendTyping s) (data : Set (FreeMonoid Bool))).lang := by
  intro h
  have he := (DirectWordRec.word_soundness_and_coverage data_sub one_letter_subst).1 h
  change 0 = 1 at he
  exact (by decide : 0 ≠ (1 : ℕ)) he

example : of false ∈
    (DirectWordRec.grammar (extendTyping s) (data : Set (FreeMonoid Bool))).lang :=
  (DirectWordRec.word_soundness_and_coverage data_sub one_letter_subst).2 (by change of false ∈ data; decide)

end P11.FixedTyping.NullableWordSmoke
