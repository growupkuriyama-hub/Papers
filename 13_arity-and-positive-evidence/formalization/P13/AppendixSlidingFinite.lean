import P13.AppendixSlidingImage
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finite.Sum

/-! Bounded lists and boundary codes form finite types over a finite
alphabet. This proof does not bound the length of the chosen positive
word representing a long image element. -/
namespace P13.AppendixSliding

variable {A H : Type*}

def Bounded (A : Type*) (n : ℕ) := {w : List A // w.length ≤ n}

private def fromSlots (n : ℕ) (s : (i : Fin (n+1)) × (Fin i.val → A)) : Bounded A n :=
  ⟨List.ofFn s.2,by rw [List.length_ofFn]; exact Nat.le_of_lt_succ s.1.isLt⟩

instance [Finite A] (n : ℕ) : Finite (Bounded A n) :=
  Finite.of_surjective (fromSlots n) (by
    intro w
    let i : Fin (n+1) := ⟨w.val.length,Nat.lt_succ_of_le w.property⟩
    refine ⟨⟨i,fun j => w.val[j.val]'j.isLt⟩,Subtype.ext ?_⟩
    exact List.ofFn_getElem w.val)

def BoundedCode (A : Type*) (n : ℕ) := Bounded A n ⊕ (Bounded A n × Bounded A n)

instance [Finite A] (n : ℕ) : Finite (BoundedCode A n) :=
  inferInstanceAs (Finite (Bounded A n ⊕ (Bounded A n × Bounded A n)))

def eraseBounds {n : ℕ} : BoundedCode A n → WindowCode A
  | .inl w => .inl w.val
  | .inr (p,q) => .inr (p.val,q.val)

theorem window_bounded (k : ℕ) (w : List A) :
    ∃ c : BoundedCode A (2*k),eraseBounds c=windowCode k w := by
  by_cases h : 2*k ≤ w.length
  · have hL : k ≤ 2*k := by omega
    refine ⟨.inr (⟨w.take k,(List.length_take_le k w).trans hL⟩,⟨suffix k w,?_⟩),?_⟩
    · rw [length_suffix]
      exact (Nat.min_le_left _ _).trans hL
    · simp [eraseBounds,windowCode,isLong,h]
  · refine ⟨.inl ⟨w,by omega⟩,?_⟩
    simp [eraseBounds,windowCode,isLong,h]

variable [Monoid H]

noncomputable def boundedImageCode {b k} {ν : List A → H} (c : Image b k ν) :
    BoundedCode A (2*k) × H :=
  ((window_bounded k c.rep).choose,c.val.2)

theorem boundedImageCode_inj {b k} {ν : List A → H} :
    Function.Injective (boundedImageCode (b:=b) (k:=k) (ν:=ν)) := by
  intro c d h
  have hc := (window_bounded k c.rep).choose_spec
  have hd := (window_bounded k d.rep).choose_spec
  have hW := congrArg (fun x => eraseBounds x.1) h
  have hG := congrArg Prod.snd h
  refine Subtype.ext (Prod.ext ?_ hG)
  change eraseBounds (window_bounded k c.rep).choose =
    eraseBounds (window_bounded k d.rep).choose at hW
  rw [hc,hd] at hW
  rw [←c.rep_spec,←d.rep_spec]
  exact hW

instance [Finite A] [Finite H] {b k} {ν : List A → H} : Finite (Image b k ν) :=
  Finite.of_injective _ boundedImageCode_inj

end P13.AppendixSliding
