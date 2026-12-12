import P13.Colour
import Mathlib.Data.List.Lex
import Mathlib.Data.Set.Finite.Basic

/-! The reduction relation from the uniform reduction theorem.
This file gives terminal states and soundness, without pretending
that finite minimization is a polynomial-time implementation. -/
namespace P13

open P11.FixedTyping

variable {A S T : Type*} [Semigroup S] [Semigroup T]

theorem LoopCut.joint_agrees_iff (D : LoopCut A)
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) :
    D.Agrees (joint s t) ↔ D.Agrees s ∧ D.Agrees t := by
  constructor
  · rintro ⟨hl,hr⟩
    exact ⟨⟨congrArg Prod.fst hl,congrArg Prod.fst hr⟩,
      ⟨congrArg Prod.snd hl,congrArg Prod.snd hr⟩⟩
  · rintro ⟨⟨hs₁,hs₂⟩,⟨ht₁,ht₂⟩⟩
    exact ⟨Prod.ext hs₁ ht₁,Prod.ext hs₂ ht₂⟩

/-- The chosen family can select just one pair of cuts per fixed
block, as in the paper. The third block occurs after both edits. -/
inductive Elementary (cuts : Set (LoopCut A)) : Word A → Word A → Prop where
  | forward (D : LoopCut A) (_ : D ∈ cuts) (X Y l r : Word A) :
      Elementary cuts (l*(D.z 1*X*D.z 1*Y*D.z 1)*r)
        (l*(D.z 2*X*D.z 0*Y*D.z 1)*r)
  | backward (D : LoopCut A) (_ : D ∈ cuts) (X Y l r : Word A) :
      Elementary cuts (l*(D.z 1*X*D.z 1*Y*D.z 1)*r)
        (l*(D.z 0*X*D.z 2*Y*D.z 1)*r)

namespace Elementary

variable {cuts : Set (LoopCut A)} {x y : Word A}

theorem preserves_length (h : Elementary cuts x y) : x.length=y.length := by
  cases h with
  | forward D _ X Y l r =>
    simpa only [FreeMonoid.length_mul] using congrArg (fun n => l.length+n+r.length) (D.forward_length X Y)
  | backward D _ X Y l r =>
    simpa only [FreeMonoid.length_mul] using congrArg (fun n => l.length+n+r.length) (D.backward_length X Y)

theorem preserves_counts [BEq A] (h : Elementary cuts x y) (a : A) :
    x.toList.count a=y.toList.count a := by
  cases h <;> simp only [LoopCut.z,pow_one,pow_two,pow_zero,mul_one,
    FreeMonoid.toList_mul,List.count_append] <;> omega

theorem preserves_type (h : Elementary cuts x y) (s : PosWord A →ₙ* S)
    (agree : ∀ D ∈ cuts, D.Agrees s) :
    extendTyping s x=extendTyping s y := by
  cases h with
  | forward D hD X Y l r =>
    have hh := congrArg (fun w : WithOne S =>
      extendTyping s l*(w*extendTyping s Y*extendTyping s (D.z 1))*extendTyping s r)
        (D.forward_type s (agree D hD) X)
    simpa only [map_mul] using hh
  | backward D hD X Y l r =>
    have hh := congrArg (fun w : WithOne S =>
      extendTyping s l*(w*extendTyping s Y*extendTyping s (D.z 1))*extendTyping s r)
        (D.backward_type s (agree D hD) X)
    simpa only [map_mul] using hh

theorem preserves_distribution (h : Elementary cuts x y) (s : PosWord A →ₙ* S)
    (agree : ∀ D ∈ cuts, D.Agrees s) {L : Set (Word A)} (hL : SubTwo L s) :
    WordDist L x y := by
  cases h with
  | forward D hD X Y l r =>
    exact ((D.forward_with_spare s (agree D hD) X Y L hL).append_left l).append_right r
  | backward D hD X Y l r =>
    exact ((D.backward_with_spare s (agree D hD) X Y L hL).append_left l).append_right r

end Elementary

def Decreasing [LinearOrder A] (cuts : Set (LoopCut A)) (x y : Word A) : Prop :=
  Elementary cuts x y ∧ y.toList < x.toList

abbrev Reduction [LinearOrder A] (cuts : Set (LoopCut A)) :=
  Relation.ReflTransGen (Decreasing cuts)

namespace Reduction

variable [LinearOrder A] {cuts : Set (LoopCut A)} {x y : Word A}

theorem length (h : Reduction cuts x y) : x.length=y.length := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans step.1.preserves_length

theorem counts (h : Reduction cuts x y) (a : A) : x.toList.count a=y.toList.count a := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans (step.1.preserves_counts a)

theorem typing (h : Reduction cuts x y) (s : PosWord A →ₙ* S)
    (agree : ∀ D ∈ cuts, D.Agrees s) : extendTyping s x=extendTyping s y := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans (step.1.preserves_type s agree)

theorem distribution (h : Reduction cuts x y) (s : PosWord A →ₙ* S)
    (agree : ∀ D ∈ cuts, D.Agrees s) {L : Set (Word A)} (hL : SubTwo L s) :
    WordDist L x y := by
  induction h with
  | refl => exact WordDist.refl _
  | tail _ step ih => exact ih.trans (step.1.preserves_distribution s agree hL)

end Reduction

private theorem length_finite [Finite A] (n : ℕ) :
    {x : Word A | x.length=n}.Finite := by
  let encode (w : {x : Word A | x.length=n}) (i : Fin n) : A :=
    w.val.toList[i.val]'(by change i.val<w.val.length; rw [w.property]; exact i.isLt)
  have hI : Function.Injective encode := by
    intro x y h
    apply Subtype.ext
    apply FreeMonoid.toList.injective
    apply List.ext_getElem (show x.val.length=y.val.length from x.property.trans y.property.symm)
    intro i hi hj
    have hi' : i<n := by
      change i<x.val.length at hi
      rwa [x.property] at hi
    let p : Fin n := ⟨i,hi'⟩
    exact congrFun h p
  letI : Finite {x : Word A | x.length=n} := Finite.of_injective encode hI
  exact Set.toFinite _

/-- Every word has a reachable irreducible of the same length.
This is an existence theorem. It does not certify the manuscript's
bounded regular language or polynomial-time algorithm. -/
theorem exists_irreducible [Finite A] [LinearOrder A] (cuts : Set (LoopCut A))
    (x : Word A) : ∃ y, Reduction cuts x y ∧ ∀ z, ¬Decreasing cuts y z := by
  let R : Set (Word A) := {y | Reduction cuts x y}
  have hfin : R.Finite := (length_finite x.length).subset (fun _ h => (Reduction.length h).symm)
  obtain ⟨y,hy,hmin⟩ :=
    Set.Finite.exists_minimal_wrt FreeMonoid.toList R hfin ⟨x,Relation.ReflTransGen.refl⟩
  refine ⟨y,hy,?_⟩
  intro z hz
  have hR : z ∈ R := Relation.ReflTransGen.tail hy hz
  exact hz.2.ne (hmin z hR hz.2.le).symm

private theorem lex_append_suffix_of_length [LT A] {x y : List A} (l : List A)
    (h : List.Lex (· < ·) x y) (hLen : x.length=y.length) :
    List.Lex (· < ·) (x++l) (y++l) := by
  induction h with
  | nil => simp at hLen
  | cons _ ih => exact .cons (ih (by simpa only [List.length_cons,Nat.add_right_cancel_iff] using hLen))
  | rel h => exact .rel h

theorem Elementary.put_in_context {cuts : Set (LoopCut A)} {x y : Word A}
    (h : Elementary cuts x y) (p q : Word A) :
    Elementary cuts (p*x*q) (p*y*q) := by
  cases h with
  | forward D hD X Y l r =>
    simpa only [mul_assoc] using Elementary.forward D hD X Y (p*l) (r*q)
  | backward D hD X Y l r =>
    simpa only [mul_assoc] using Elementary.backward D hD X Y (p*l) (r*q)

theorem Decreasing.put_in_context [LinearOrder A] {cuts : Set (LoopCut A)}
    {x y : Word A} (h : Decreasing cuts x y) (p q : Word A) :
    Decreasing cuts (p*x*q) (p*y*q) := by
  refine ⟨h.1.put_in_context p q,?_⟩
  change List.Lex (· < ·) _ _
  have hl : y.toList.length=x.toList.length := h.1.preserves_length.symm
  have hs := lex_append_suffix_of_length q.toList h.2 hl
  have hp := List.Lex.append_left (· < ·) hs p.toList
  simpa only [FreeMonoid.toList_mul,List.append_assoc] using hp

theorem irreducible_factor [LinearOrder A] {cuts : Set (LoopCut A)} (p x q : Word A)
    (hirr : ∀ y, ¬ Decreasing cuts (p*x*q) y) : ∀ y, ¬Decreasing cuts x y :=
  fun y h => hirr (p*y*q) (h.put_in_context p q)

end P13
