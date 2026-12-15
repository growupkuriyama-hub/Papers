import KuriyamaMathlib.Foundation.Grammar
import Mathlib.Data.Finset.Basic

namespace KuriyamaMathlib.Foundation

universe u v w

variable {S : Type u} {O : S → Type v} {B : S → Type w}
variable {h : (i : S) → O i → B i}

inductive Generated (ops : Set (TypedOp O B h)) : (i : S) → O i → Prop
  | step (f : TypedOp O B h) (hf : f ∈ ops)
      (xs : (j : Fin f.arity) → O (f.arg j))
      (hs : ∀ j, Generated ops (f.arg j) (xs j)) : Generated ops f.out (f.eval xs)

/-- Supply an argument to a single omitted position of a heterogeneous tuple. -/
def splice {m : Nat} {A : Fin m → Type v} (j : Fin m)
    (siblings : (i : Fin m) → i ≠ j → A i) (x : A j) (i : Fin m) : A i :=
  if hi : i = j then hi.symm ▸ x else siblings i hi

@[simp] theorem splice_self {m : Nat} {A : Fin m → Type v} (j : Fin m)
    (siblings : (i : Fin m) → i ≠ j → A i) (x : A j) :
    splice j siblings x j = x := by simp [splice]

@[simp] theorem splice_other {m : Nat} {A : Fin m → Type v} {j i : Fin m}
    (siblings : (i : Fin m) → i ≠ j → A i) (x : A j) (hi : i ≠ j) :
    splice j siblings x i = siblings i hi := by simp [splice, hi]

/-- The extensional functions represented by one-hole terms: a hole,
    or one operation around an existing context and generated siblings. -/
inductive LinearContext (ops : Set (TypedOp O B h)) :
    (i out : S) → (O i → O out) → Prop
  | hole (i : S) : LinearContext ops i i id
  | step (f : TypedOp O B h) (hf : f ∈ ops) (j : Fin f.arity)
      (siblings : (l : Fin f.arity) → l ≠ j → O (f.arg l))
      (hs : ∀ l hl, Generated ops (f.arg l) (siblings l hl))
      {i : S} {c : O i → O (f.arg j)}
      (hc : LinearContext ops i (f.arg j) c) :
      LinearContext ops i f.out (fun x => f.eval (splice j siblings (c x)))

namespace LinearContext

variable {ops : Set (TypedOp O B h)}

theorem comp {i j k : S} {outer : O j → O k} {inner : O i → O j}
    (houter : LinearContext ops j k outer) (hinner : LinearContext ops i j inner) :
    LinearContext ops i k (outer ∘ inner) := by
  induction houter with
  | hole => exact hinner
  | step f hf l siblings hs hc ih =>
    exact .step f hf l siblings hs (ih hinner)

theorem respects {i k : S} {c : O i → O k}
    (hc : LinearContext ops i k c) {x y : O i} (he : h i x = h i y) :
    h k (c x) = h k (c y) := by
  induction hc with
  | hole => exact he
  | step f hf j siblings hs hc ih =>
    rw [f.preserves, f.preserves]
    apply congrArg f.evalType
    funext l
    by_cases hl : l = j
    · subst l
      simpa only [splice_self] using ih he
    · simp only [splice_other _ _ hl]

end LinearContext

def termModel (ops : Set (TypedOp O B h)) (obs : S) : ContextModel S O B obs where
  typeOf := h
  generated := fun i => {x | Generated ops i x}
  context := fun i => {c | LinearContext ops i obs c}
  respects := fun hc he => LinearContext.respects hc he

/-- Lemma 3.2, with truly dependent sort profiles and arbitrary finite arity.
    Intermediate tuples choose arguments from either side at each index. -/
theorem distribution_congruence {ops : Set (TypedOp O B h)} {obs : S}
    {L : Set (O obs)} {f : TypedOp O B h} (hf : f ∈ ops)
    (s t : (j : Fin f.arity) → O (f.arg j))
    (hs : ∀ j, Generated ops _ (s j)) (ht : ∀ j, Generated ops _ (t j))
    (he : ∀ j, (termModel ops obs).dist L (s j) = (termModel ops obs).dist L (t j)) :
    (termModel ops obs).dist L (f.eval s) = (termModel ops obs).dist L (f.eval t) := by
  classical
  ext c
  by_cases hc : LinearContext ops f.out obs c
  · let mixed (I : Finset (Fin f.arity)) (j : Fin f.arity) :=
      if j ∈ I then t j else s j
    have hgen (I : Finset (Fin f.arity)) (j : Fin f.arity) :
        Generated ops _ (mixed I j) := by
      by_cases hj : j ∈ I <;> simp [mixed, hj, hs, ht]
    have transfer (I : Finset (Fin f.arity)) :
        c (f.eval (mixed I)) ∈ L ↔ c (f.eval s) ∈ L := by
      induction I using Finset.induction_on with
      | empty =>
        have eq : mixed ∅ = s := by funext j; simp [mixed]
        rw [eq]
      | @insert j I hj ih =>
        let siblings := fun l (_ : l ≠ j) => mixed I l
        let d := fun x => c (f.eval (splice j siblings x))
        have hctx : LinearContext ops (f.arg j) obs d :=
          hc.comp (.step f hf j siblings (fun l _ => hgen I l) (.hole _))
        have hcmp : d (s j) ∈ L ↔ d (t j) ∈ L := by
          constructor
          · intro hl
            have hh : d ∈ (termModel ops obs).dist L (s j) := ⟨hctx, hl⟩
            exact ((he j) ▸ hh).2
          · intro hl
            have hh : d ∈ (termModel ops obs).dist L (t j) := ⟨hctx, hl⟩
            exact ((he j).symm ▸ hh).2
        have e1 : splice j siblings (s j) = mixed I := by
          funext l
          by_cases hl : l = j
          · subst l
            simp [mixed, hj]
          · simp [siblings, hl]
        have e2 : splice j siblings (t j) = mixed (insert j I) := by
          funext l
          by_cases hl : l = j
          · subst l
            simp [mixed]
          · simp [siblings, mixed, hl]
        change c (f.eval (splice j siblings (s j))) ∈ L ↔
          c (f.eval (splice j siblings (t j))) ∈ L at hcmp
        rw [e1, e2] at hcmp
        exact hcmp.symm.trans ih
    have eu : mixed Finset.univ = t := by funext j; simp [mixed]
    have hfinal := transfer Finset.univ
    rw [eu] at hfinal
    change (LinearContext ops f.out obs c ∧ c (f.eval s) ∈ L) ↔
      (LinearContext ops f.out obs c ∧ c (f.eval t) ∈ L)
    simp [hc, hfinal]
  · change (LinearContext ops f.out obs c ∧ c (f.eval s) ∈ L) ↔
      (LinearContext ops f.out obs c ∧ c (f.eval t) ∈ L)
    simp [hc]

end KuriyamaMathlib.Foundation
