import P13.BooleanTypingProduct
import P13.MainEvidenceBoundary

/-! Compilation of regular tuple labels: separate components by a
new letter, and compare the image of the entire serialization in
the finite product of the recognizing transition monoids. -/
namespace P13.RegularTupleLabels
open P11.FixedTyping P13.TupleContext

variable {A : Type} {M : Type*} [Monoid M]

def separator : Word (A⊕Unit) := FreeMonoid.of (.inr ())

def embedWords : Word A →* Word (A⊕Unit) := FreeMonoid.map Sum.inl

def serialize {d : ℕ} (x : Tuple A d) : Word (A⊕Unit) :=
  (List.ofFn fun i : Fin d =>
    embedWords (x i).val * (if i.val+1<d then separator else 1)).prod

def serializedType (p : Word (A⊕Unit) →* M) : PosWord A →ₙ* M where
  toFun v := p (embedWords v.val)
  map_mul' u v := by simp

def compiledType (p : Word (A⊕Unit) →* M) : PosWord A →ₙ* (serializedType p).srange :=
  (serializedType p).srangeRestrict

theorem compiledType_onto (p : Word (A⊕Unit) →* M) : Function.Surjective (compiledType p) :=
  MulHom.srangeRestrict_surjective _

theorem equal_serialized {d : ℕ} (p : Word (A⊕Unit) →* M) {x y : Tuple A d}
    (h : type (compiledType p) x=type (compiledType p) y) :
    p (serialize x)=p (serialize y) := by
  unfold serialize
  rw [map_list_prod,map_list_prod]
  simp only [List.map_ofFn,Function.comp_def,map_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  have hi := congrArg Subtype.val (congrFun h i)
  change p (embedWords (x i).val)=p (embedWords (y i).val) at hi
  rw [hi]

def CellPromise (cell : (d : ℕ) → Tuple A d → Set M) (L : Set (Word A)) (h : ℕ) : Prop :=
  ∀ d, 0<d → d≤h → ∀ {x y : Tuple A d},
    (∀ a, a∈cell d x ↔ a∈cell d y) →
    (∃ E : TupleContext A d, E.accepts L x ∧ E.accepts L y) →
    distribution L x=distribution L y

theorem compiled_promise (p : Word (A⊕Unit) →* M) (cell : (d : ℕ)→Tuple A d→Set M)
    (hRecognize : ∀ d (x y : Tuple A d), p (serialize x)=p (serialize y) → cell d x=cell d y)
    {L : Set (Word A)} {h : ℕ} (hp : CellPromise cell L h) :
    SubUpTo (compiledType p) L h := by
  intro d hd hdh x y hEq hShare
  have he := hRecognize d x y (equal_serialized p hEq)
  exact ⟨hEq,hp d hd hdh (fun a => by rw [he]) hShare⟩

omit [Monoid M] in
theorem representative_extends_to_cell {d : ℕ} (cell : (d : ℕ)→Tuple A d→Set M)
    {L : Set (Word A)} {h : ℕ} (hp : CellPromise cell L h) (hd : 0<d) (hdh : d≤h)
    {x y z : Tuple A d} (hC : cell d x=cell d y)
    {E : TupleContext A d} (hx : E.accepts L x) (hy : E.accepts L y)
    (hZ : distribution L x=distribution L z) :
    distribution L y=distribution L z :=
  (hp d hd hdh (fun a => by rw [hC]) ⟨E,hx,hy⟩).symm.trans hZ

end P13.RegularTupleLabels
