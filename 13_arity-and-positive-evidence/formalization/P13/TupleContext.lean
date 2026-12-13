import P13.Arity
import Mathlib.Data.List.OfFn

/-! The arbitrary-arity positive substitution promise of Paper 13 §2.1. -/
namespace P13

open P11.FixedTyping

abbrev Tuple (A : Type*) (d : ℕ) := Fin d → PosWord A

structure TupleContext (A : Type*) (d : ℕ) where
  left : Word A
  gaps : Fin (d-1) → PosWord A
  right : Word A

namespace TupleContext

variable {A S : Type*} [Semigroup S] {d : ℕ}

def fill (E : TupleContext A d) (x : Tuple A d) : Word A :=
  E.left * (List.ofFn fun i : Fin d => (x i).val *
    (if h : i.val < d-1 then (E.gaps ⟨i.val,h⟩).val else 1)).prod * E.right

def accepts (L : Set (Word A)) (E : TupleContext A d) (x : Tuple A d) : Prop := E.fill x ∈ L

def distribution (L : Set (Word A)) (x : Tuple A d) : Set (TupleContext A d) :=
  {E | E.accepts L x}

def totalLength (x : Tuple A d) : ℕ := (List.ofFn fun i => (x i).val.length).sum

def type (s : PosWord A →ₙ* S) (x : Tuple A d) : Fin d → S := fun i => s (x i)

def typedEquiv (s : PosWord A →ₙ* S) (L : Set (Word A)) (x y : Tuple A d) : Prop :=
  type s x = type s y ∧ distribution L x = distribution L y

def SubAt (s : PosWord A →ₙ* S) (L : Set (Word A)) (d : ℕ) : Prop :=
  ∀ ⦃x y : Tuple A d⦄, type s x = type s y →
    (∃ E : TupleContext A d, E.accepts L x ∧ E.accepts L y) → typedEquiv s L x y

def SubUpTo (s : PosWord A →ₙ* S) (L : Set (Word A)) (upper : ℕ) : Prop :=
  ∀ d, 0 < d → d ≤ upper → SubAt s L d

theorem accept_of_equiv {s : PosWord A →ₙ* S} {L : Set (Word A)} {x y : Tuple A d}
    (h : typedEquiv s L x y) (E : TupleContext A d) : E.accepts L x ↔ E.accepts L y := by
  change E ∈ distribution L x ↔ E ∈ distribution L y
  rw [h.2]

theorem rectangle {s : PosWord A →ₙ* S} {L : Set (Word A)} {x y : Tuple A d}
    (h : SubAt s L d) (ht : type s x = type s y) {E F : TupleContext A d}
    (hx : E.accepts L x) (hy : E.accepts L y) (hF : F.accepts L x) :
    F.accepts L y :=
  (accept_of_equiv (h ht ⟨E,hx,hy⟩) F).mp hF

theorem one_context_one_class {s : PosWord A →ₙ* S} {L : Set (Word A)}
    (h : SubAt s L d) {X : Set (Tuple A d)} {u : Fin d → S}
    (hType : ∀ x ∈ X, type s x = u)
    (hDist : X.Pairwise fun x y => ¬typedEquiv s L x y)
    {x y : Tuple A d} (hx : x ∈ X) (hy : y ∈ X)
    {E : TupleContext A d} (hEx : E.accepts L x) (hEy : E.accepts L y) : x=y := by
  by_contra hne
  exact hDist hx hy hne (h ((hType x hx).trans (hType y hy).symm) ⟨E,hEx,hEy⟩)

theorem context_determines_length {s : PosWord A →ₙ* S} {L : Set (Word A)}
    (h : SubAt s L d) {X : Set (Tuple A d)} {u : Fin d → S}
    (hType : ∀ x ∈ X, type s x = u)
    (hDist : ∀ x ∈ X, ∀ y ∈ X, totalLength x ≠ totalLength y → ¬typedEquiv s L x y)
    {x y : Tuple A d} (hx : x ∈ X) (hy : y ∈ X)
    {E : TupleContext A d} (hEx : E.accepts L x) (hEy : E.accepts L y) :
    totalLength x = totalLength y := by
  by_contra hne
  exact hDist x hx y hy hne (h ((hType x hx).trans (hType y hy).symm) ⟨E,hEx,hEy⟩)

theorem fill_one (E : TupleContext A 1) (x : Tuple A 1) :
    E.fill x = E.left * (x 0).val * E.right := by
  simp [fill,List.ofFn_succ]

def toTwo (E : TupleContext A 2) : TwoContext A := ⟨E.left,E.gaps 0,E.right⟩

def ofTwo (E : TwoContext A) : TupleContext A 2 := ⟨E.left,fun _ => E.gap,E.right⟩

theorem fill_two (E : TupleContext A 2) (x : Tuple A 2) :
    E.fill x = E.toTwo.fill (x 0) (x 1) := by
  simp [fill,List.ofFn_succ, toTwo, TwoContext.fill, mul_assoc]

private def two (x y : PosWord A) : Tuple A 2 := fun i => if i=0 then x else y

theorem subAt_two_iff (s : PosWord A →ₙ* S) (L : Set (Word A)) :
    SubAt s L 2 ↔ SubTwo L s := by
  constructor
  · intro h x₀ x₁ y₀ y₁ h₀ h₁ hshare
    have ht : type s (two x₀ x₁) = type s (two y₀ y₁) := by
      funext i
      by_cases hi : i=0 <;> simp [type,two,hi,h₀,h₁]
    obtain ⟨E,hx,hy⟩ := hshare
    have eqv := h ht ⟨ofTwo E,
      by simpa [accepts,fill_two,toTwo,ofTwo,two] using hx,
      by simpa [accepts,fill_two,toTwo,ofTwo,two] using hy⟩
    intro F
    simpa [accepts,fill_two,toTwo,ofTwo,two] using accept_of_equiv eqv (ofTwo F)
  · intro h x y ht hshare
    obtain ⟨E,hx,hy⟩ := hshare
    have heq := h (congrFun ht 0) (congrFun ht 1)
      ⟨E.toTwo,by simpa only [accepts,fill_two] using hx,
        by simpa only [accepts,fill_two] using hy⟩
    refine ⟨ht,Set.ext fun F => ?_⟩
    simpa only [distribution,Set.mem_setOf_eq,accepts,fill_two] using heq F.toTwo

private def surround (l r : Word A) : TupleContext A 1 :=
  ⟨l,Fin.elim0,r⟩

theorem subAt_one_iff (s : PosWord A →ₙ* S) (L : Set (Word A)) :
    SubAt s L 1 ↔ SubOne L s := by
  constructor
  · intro h x y ht hshare
    let xx : Tuple A 1 := fun _ => x
    let yy : Tuple A 1 := fun _ => y
    obtain ⟨l,r,hx,hy⟩ := hshare
    have hType : type s xx = type s yy := funext fun _ => ht
    have heq := h hType ⟨surround l r,
      by simpa [accepts,fill_one,surround,xx] using hx,
      by simpa [accepts,fill_one,surround,yy] using hy⟩
    intro p q
    simpa [accepts,fill_one,surround,xx,yy] using accept_of_equiv heq (surround p q)
  · intro h x y ht hshare
    obtain ⟨E,hx,hy⟩ := hshare
    have heq := h (congrFun ht 0) ⟨E.left,E.right,by simpa only [accepts,fill_one] using hx,
      by simpa only [accepts,fill_one] using hy⟩
    refine ⟨ht,Set.ext fun F => ?_⟩
    simpa only [distribution,Set.mem_setOf_eq,accepts,fill_one] using heq F.left F.right

end TupleContext
end P13
