import P13.MCFGResetCost
import Mathlib.Data.Fintype.Prod

/-! Every component of each child occupies a contiguous substring
of some component of its parent. The concrete inventory enumerates
at most two endpoints of an actual query per component. -/
namespace P13.MCFG.Substring
open P11.FixedTyping FreeMonoid

variable {A : Type*}

def Factor (u v : Word A) : Prop := ∃ p q : Word A, v=p*u*q

theorem Factor.refl (u : Word A) : Factor u u := ⟨1,1,by simp⟩

theorem Factor.trans {u v w : Word A} (huv : Factor u v) (hvw : Factor v w) : Factor u w := by
  obtain ⟨p,q,rfl⟩ := huv
  obtain ⟨x,y,rfl⟩ := hvw
  exact ⟨x*p,q*y,by simp only [mul_assoc]⟩

private theorem var_mem_of_read {r : ℕ} {arity : Fin r→ℕ}
    {p : List (Symbol A arity)} {v : Var arity} (h : v∈readVars p) : Sum.inr v∈p := by
  induction p with
  | nil => contradiction
  | cons z p ih =>
    cases z with
    | inl a => exact List.mem_cons_of_mem _ (ih h)
    | inr u =>
      rw [readVars,List.mem_cons] at h
      rcases h with rfl|h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

theorem child_component_factor {r d : ℕ} {arity : Fin r→ℕ}
    (rule : Rule A d arity) (xs : (i : Fin r)→Tuple A (arity i))
    (i : Fin r) (j : Fin (arity i)) :
    ∃ k : Fin d, Factor (xs i j).val (rule.eval xs k).val := by
  let v : Var arity := ⟨i,j⟩
  have hv : v∈enumerate arity :=
    List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
  have hm := var_mem_of_read (rule.linear.mem_iff.mpr hv)
  obtain ⟨p,hp,hm⟩ := List.mem_flatten.mp hm
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hp
  obtain ⟨pre,post,he⟩ := List.mem_iff_append.mp hm
  refine ⟨k,spell xs pre,spell xs post,?_⟩
  change spell xs (rule.body k)=_
  rw [he,spell_append,spell_cons]
  exact (mul_assoc _ _ _).symm

section Enumeration
variable [DecidableEq A]

local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def slice (w : Word A) (p : Fin (w.length+1)×Fin (w.length+1)) : Word A :=
  ofList ((w.toList.drop p.1.val).take p.2.val)

def words (w : Word A) : Finset (Word A) :=
  Finset.univ.image (slice w)

omit [DecidableEq A] in
theorem slice_factor (w : Word A) (p : Fin (w.length+1)×Fin (w.length+1)) :
    Factor (slice w p) w := by
  refine ⟨ofList (w.toList.take p.1.val),ofList (w.toList.drop (p.1.val+p.2.val)),?_⟩
  apply FreeMonoid.toList.injective
  simp only [FreeMonoid.toList_mul,FreeMonoid.toList_ofList,slice,List.append_assoc,←List.drop_drop,
    List.take_append_drop]

omit [DecidableEq A] in
theorem factor_slice {u w : Word A} (hf : Factor u w) :
    ∃ p : Fin (w.length+1)×Fin (w.length+1), slice w p=u := by
  obtain ⟨p,q,rfl⟩ := hf
  have hL : (p*u*q).length=p.length+u.length+q.length := by simp [FreeMonoid.length_mul]
  refine ⟨(⟨p.length,by omega⟩,⟨u.length,by omega⟩),?_⟩
  apply FreeMonoid.toList.injective
  simp only [slice,FreeMonoid.toList_ofList,FreeMonoid.toList_mul,List.append_assoc,FreeMonoid.length,
    List.drop_left,List.take_left]

theorem words_exact {u w : Word A} : u∈words w ↔ Factor u w := by
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    exact slice_factor w p
  · intro h
    obtain ⟨p,rfl⟩ := factor_slice h
    exact Finset.mem_image_of_mem _ (Finset.mem_univ p)

theorem words_card (w : Word A) : (words w).card≤(w.length+1)^2 := by
  calc
    _ ≤ (Finset.univ : Finset (Fin (w.length+1)×Fin (w.length+1))).card := Finset.card_image_le
    _ = _ := by simp [Fintype.card_prod,pow_two]

end Enumeration

end P13.MCFG.Substring
