import P11.SemigroupLevelBoundary
import P11.WordOutputFibre
import P11.PolynomialWordEvidence
import Mathlib.Data.Fintype.Option

namespace P11.FixedTyping.CharacteristicWordSmoke
open FreeMonoid NullableBinaryCFG

private def G : NullableBinaryCFG Bool Unit where
  initial := Set.univ
  empty X := X = false
  terminal X _ := X = true
  single X Y := X = Y
  pair X Y Z := X = true ∧ ((Y = true ∧ Z = false) ∨ (Y = false ∧ Z = true))

private theorem parse_spec {X : Bool} (p : G.Parse X) :
    p.yield = if X then [()] else [] := by
  induction p with
  | empty h => change _ = false at h; subst_vars; rfl
  | leaf h => change _ = true at h; subst_vars; rfl
  | unit h _ ih => change _ = _ at h; simpa [Parse.yield, h] using ih
  | fork h p q hp hq =>
    change _ = true ∧ ((_ = true ∧ _ = false) ∨ (_ = false ∧ _ = true)) at h
    rcases h with ⟨rfl, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> simp [Parse.yield, hp, hq]

private theorem len_bound {w : FreeMonoid Unit} (hw : w ∈ G.lang) : w.length ≤ 1 := by
  obtain ⟨X, _, p, rfl⟩ := hw
  cases X <;> simp [FreeMonoid.length, parse_spec p]

local instance : Semigroup Bool where
  mul := (· && ·)
  mul_assoc := Bool.and_assoc

local instance : Fintype (WithOne Bool) := inferInstanceAs (Fintype (Option Bool))

private def t : PosWord Unit →ₙ* Bool := typingOfLetters (fun _ => true) true

private theorem substG : PositiveWordSubst G.lang t := by
  rintro x y _ ⟨u,v,hx,hy⟩
  have hl := len_bound hx
  have hr := len_bound hy
  simp only [length_mul] at hl hr
  have hone (w : PosWord Unit) (h : w.val.length ≤ 1) : w.val = of () := by
    have hp := w.property
    change w.val.toList.length ≤ 1 at h
    generalize he : w.val.toList = l at *
    change l.length ≤ 1 at h
    cases l with
    | nil => exact (hp (FreeMonoid.toList.injective he)).elim
    | cons a rest =>
      cases a
      cases rest with
      | nil => exact FreeMonoid.toList.injective he
      | cons b rest => simp at h
  have h := hone x (by omega)
  have h' := hone y (by omega)
  exact h ▸ h' ▸ WordDist.refl _

private noncomputable def s := extendTyping t
private theorem hs : WordSubst G.lang s := wordSubst_extendTyping substG

example : ∃ C, Characteristic s G.lang C ∧
    C.card ≤ (initialSet (G.refinement s)).card + Fintype.card (G.refinement s).Production ∧
    ∀ w ∈ C, datumCost w ≤ (Fintype.card (G.TypedRetained s)+1)*max 1 (repThickness hs) :=
  characteristic_sample_word G s hs

example : (1 : FreeMonoid Unit) ∈ (G.filterOutput s {1}).lang := by
  rw [filterOutput_lang]
  exact ⟨⟨false, trivial, .empty rfl, rfl⟩, s.map_one⟩

example : of () ∉ (G.filterOutput s {1}).lang := by
  intro h
  have ht := ((congrArg (fun L : Set (FreeMonoid Unit) => of () ∈ L)
    (filterOutput_lang G s {1})).mp h).2
  change extendTyping t (⟨of (), fun h => Nat.one_ne_zero (congrArg FreeMonoid.length h)⟩ : PosWord Unit).val = 1 at ht
  rw [extendTyping_pos] at ht
  exact WithOne.coe_ne_one ht

/-- An oversized declaration can leave most labels unproductive.
The retained label count is nevertheless bounded by the original
rule-table size, not by the number of declared labels. -/
private def sparse : RuleTable (Fin 32) Unit where
  initial := {0}
  empty := {0}
  letter := {}
  unit := {(0, 0), (31, 31)}
  pair := {(0, 0, 0)}

example :
    letI : Fintype sparse.raw.Retained := Fintype.ofFinite _
    Fintype.card sparse.raw.Retained ≤ sparse.presentationSize := by
  letI : Fintype sparse.raw.Retained := Fintype.ofFinite _
  exact (retained_table_counts sparse).1

example : Fintype.card (G.refinement s).Production ≤
    Fintype.card G.Production * (Fintype.card (WithOne Bool))^2 :=
  refinement_rule_count

end P11.FixedTyping.CharacteristicWordSmoke
