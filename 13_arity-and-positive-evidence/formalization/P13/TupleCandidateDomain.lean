import P13.TupleCandidateBudget
import Mathlib.Data.Fintype.Pi

/-! Enumerate the independent finite name and context choices for
reduced tests. No positivity is imposed on either outside word;
every internal gap and every name component is positive. -/
namespace P13.MCFG.TupleLearning.Candidates
open P11.FixedTyping P13.TupleContext

variable {A : Type*} [DecidableEq A]

local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff
local instance : DecidableEq (PosWord A) :=
  inferInstanceAs (DecidableEq {w : Word A // w≠1})

abbrev PositiveIn (B : Finset (Word A)) := {w : (↑B : Set (Word A)) // w.val≠1}

def pos (B : Finset (Word A)) (w : PositiveIn B) : PosWord A := ⟨w.val.val,w.property⟩

theorem pos_count (B : Finset (Word A)) : Fintype.card (PositiveIn B)≤B.card :=
  (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq
    (Fintype.card_coe B)

variable (B : Finset (Word A))

def tuples (d : ℕ) : Finset (Tuple A d) :=
  (Finset.univ : Finset (Fin d→PositiveIn B)).image (fun x i => pos B (x i))

theorem tuple_exact {d : ℕ} (x : Tuple A d) :
    x∈tuples B d ↔ ∀ i, (x i).val∈B := by
  constructor
  · intro h
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp h
    exact fun i => (q i).val.property
  · intro h
    let q (i : Fin d) : PositiveIn B := ⟨⟨(x i).val,h i⟩,(x i).property⟩
    exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,by funext i; exact Subtype.ext rfl⟩

theorem tuple_count (d : ℕ) : (tuples B d).card≤B.card^d := by
  calc
    _ ≤ Fintype.card (Fin d→PositiveIn B) := by
      exact Finset.card_image_le.trans (by simp)
    _ ≤ _ := by
      rw [Fintype.card_fun,Fintype.card_fin]
      exact Nat.pow_le_pow_left (pos_count B) _

abbrev ContextCode (d : ℕ) := Word A × (Tuple A (d-1) × Word A)

def interpret {d : ℕ} (p : ContextCode (A:=A) d) : TupleContext A d := ⟨p.1,p.2.1,p.2.2⟩

def contexts (d : ℕ) : Finset (ContextCode (A:=A) d) :=
  B.product ((tuples B (d-1)).product B)

theorem context_exact {d : ℕ} (E : TupleContext A d) :
    (∃ u∈contexts B d, interpret u=E) ↔
      E.left∈B ∧ (∀ i, (E.gaps i).val∈B) ∧ E.right∈B := by
  constructor
  · rintro ⟨⟨p,q,r⟩,hp,rfl⟩
    have hB := Finset.mem_product.mp hp
    have hG := Finset.mem_product.mp hB.2
    exact ⟨hB.1,(tuple_exact B q).mp hG.1,hG.2⟩
  · rintro ⟨hl,hg,hr⟩
    exact ⟨(E.left,E.gaps,E.right),Finset.mem_product.mpr
      ⟨hl,Finset.mem_product.mpr ⟨(tuple_exact B _).mpr hg,hr⟩⟩,by cases E; rfl⟩

theorem context_count (d : ℕ) : (contexts B d).card≤ B.card*(B.card^(d-1)*B.card) := by
  change (B ×ˢ ((tuples B (d-1)) ×ˢ B)).card ≤ _
  rw [Finset.card_product,Finset.card_product]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (tuple_count B _))

end P13.MCFG.TupleLearning.Candidates
