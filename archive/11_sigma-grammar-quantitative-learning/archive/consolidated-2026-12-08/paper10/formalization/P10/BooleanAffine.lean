import P10.GroupThickness
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

namespace P10
open scoped BigOperators

def GroupTransform.trivial (G : Type*) [Group G] : GroupTransform G :=
  ⟨fun _ => 1,false,by intro x y; simp⟩

-- Multiplicative notation for the additive group of the field with two
-- elements. Each coefficient is either 0 (omit the value) or 1 (keep it).
def BooleanAffine {S : Signature.{0}} (a : Algebra S (Multiplicative (ZMod 2))) : Prop :=
  ∀ f, ∃ (offset : Multiplicative (ZMod 2)) (mask : Fin (S.arity f) → Bool),
    ∀ v, a.op f v = offset * ∏ i, (if mask i then v i else 1)

noncomputable def BooleanAffine.wordObserver {S : Signature.{0}}
    {a : Algebra S (Multiplicative (ZMod 2))} (ha : BooleanAffine a) : WordObserver a := by
  classical
  choose offset mask he using ha
  refine ⟨fun f => WordAtom.constant (offset f) :: List.ofFn
    (fun i => WordAtom.letter i (if mask f i then GroupTransform.identity
      else GroupTransform.trivial _)),?_⟩
  intro f v
  rw [GroupWord.value_cons,he f v]
  change offset f * _ = _
  congr 1
  unfold GroupWord.value
  simp only [List.map_ofFn,Function.comp_apply,List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : mask f i = true <;> simp [h,WordAtom.eval,GroupTransform.identity,GroupTransform.trivial]

theorem BooleanAffine.wordObserver_linear {S : Signature.{0}}
    {a : Algebra S (Multiplicative (ZMod 2))} (ha : BooleanAffine a) :
    (ha.wordObserver).Linear := by
  classical
  intro f i
  unfold BooleanAffine.wordObserver
  let mask := (ha f).choose_spec.choose
  have hl :
      GroupWord.letters (List.ofFn fun (j : Fin (S.arity f)) =>
        WordAtom.letter j (if mask j then GroupTransform.identity
        else GroupTransform.trivial (Multiplicative (ZMod 2)))) = List.finRange (S.arity f) := by
    unfold GroupWord.letters
    rw [List.ofFn_eq_map,List.filterMap_map]
    simp [Function.comp_def,WordAtom.label?]
  have hcount : (List.finRange (S.arity f)).count i = 1 :=
    List.count_eq_one_of_mem (List.nodup_finRange _) (by simp)
  simp only [GroupWord.letters,List.filterMap_cons,WordAtom.label?] at hl ⊢
  exact hl ▸ hcount

theorem RTG.boolean_affine_thickness_bound {S : Signature.{0}} {Q : Type}
    [Fintype Q] (g : RTG S Q) (a : Algebra S (Multiplicative (ZMod 2)))
    (ha : BooleanAffine a) (r : Nat) (hp : ∀ q, g.productive q)
    (hr : ∀ q f qs, g.rule q f qs → S.arity f ≤ r) :
    let θ := g.ordinaryThickness
    g.typedThickness a ≤ θ + (g.realizedPairs a).card*(1+(r-1)*θ) := by
  have h := g.typedThickness_linear_finite_group a ha.wordObserver ha.wordObserver_linear r hp hr
  simpa [Fintype.card_multiplicative,ZMod.card] using h

def BinaryAffine (f : Bool → Bool → Bool) : Prop :=
  ∃ p q b : Bool, ∀ x y, f x y = ((b ^^ (p && x)) ^^ (q && y))

def BinaryAndWithPolarity (f : Bool → Bool → Bool) : Prop :=
  ∃ p q b : Bool, ∀ x y, f x y = (((x ^^ p) && (y ^^ q)) ^^ b)

private def binaryTable (a b c d : Bool) (x y : Bool) : Bool :=
  if x then if y then d else c else if y then b else a

private theorem binary_tables :
    ∀ a b c d, ¬ BinaryAffine (binaryTable a b c d) ↔
      BinaryAndWithPolarity (binaryTable a b c d) := by
  unfold BinaryAffine BinaryAndWithPolarity binaryTable
  decide

theorem binary_nonaffine_iff_and_with_polarity (f : Bool → Bool → Bool) :
    ¬ BinaryAffine f ↔ BinaryAndWithPolarity f := by
  have h : f = binaryTable (f false false) (f false true) (f true false) (f true true) := by
    funext x y
    cases x <;> cases y <;> rfl
  exact h ▸ binary_tables (f false false) (f false true) (f true false) (f true true)

private theorem binary_tables_second_difference :
    ∀ a b c d, ¬ BinaryAffine (binaryTable a b c d) ↔ (((a ^^ b) ^^ c) ^^ d) = true := by
  unfold BinaryAffine binaryTable
  decide

theorem binary_nonaffine_iff_second_difference (f : Bool → Bool → Bool) :
    ¬ BinaryAffine f ↔
      (((f false false ^^ f false true) ^^ f true false) ^^ f true true) = true := by
  have h : f = binaryTable (f false false) (f false true) (f true false) (f true true) := by
    funext x y
    cases x <;> cases y <;> rfl
  exact h ▸ binary_tables_second_difference (f false false) (f false true) (f true false) (f true true)

end P10
