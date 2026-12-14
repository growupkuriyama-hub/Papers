import P13.ParikhFiniteLinear
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A generated commutative tail is exactly a vector of natural
coefficients on the explicit generator positions. Duplicate
generators do not cause any ambiguity in the accepted set. -/
namespace P13.Parikh
open scoped BigOperators
variable {W : Type*} [AddCommMonoid W]

def coeffValue {n : ℕ} (p : Fin n→W) (k : Fin n→ℕ) : W :=
  ∑ i,k i • p i

theorem LinearCode.coeff_exact (C : LinearCode W) (v : W) :
    C.accepts v ↔ ∃ k : Fin C.periods.length→ℕ,
      C.base+coeffValue C.periods.get k=v := by
  have core (xs : List W) (u : W) :
      (∃ l : List W, (∀ p∈l,p∈xs) ∧ l.sum=u) ↔
      ∃ k : Fin xs.length→ℕ, coeffValue xs.get k=u := by
    induction xs generalizing u with
    | nil =>
      constructor
      · rintro ⟨l,hL,rfl⟩
        cases l with
        | nil => exact ⟨Fin.elim0,by simp [coeffValue]⟩
        | cons hd tl => exact (List.not_mem_nil (hL _ List.mem_cons_self)).elim
      · rintro ⟨k,rfl⟩
        exact ⟨[],by simp [coeffValue]⟩
    | cons p ps ih =>
      classical
      constructor
      · rintro ⟨l,hL,rfl⟩
        let rem := l.filter (fun q => decide (q≠p))
        have ht (q) (hq : q∈rem) : q∈ps := by
          obtain ⟨hIn,hNe⟩ := List.mem_filter.mp hq
          exact (List.mem_cons.mp (hL q hIn)).resolve_left (of_decide_eq_true hNe)
        obtain ⟨k,hK⟩ := (ih rem.sum).mp ⟨rem,ht,rfl⟩
        let hp := l.filter (fun q => decide (q=p))
        have hPart : hp.sum+rem.sum=l.sum := by
          have hh := List.filter_append_perm (fun q => decide (q=p)) l
          have he : (l.filter (fun q => !decide (q=p)))=rem := by
            congr 1
            funext q
            by_cases e : q=p <;> simp [e]
          rw [he] at hh
          exact (List.sum_append ..).symm.trans hh.sum_eq
        have hRep : hp = List.replicate hp.length p := by
          apply List.eq_replicate_of_mem
          intro q hq
          exact of_decide_eq_true (List.mem_filter.mp hq).2
        refine ⟨Fin.cases hp.length k,?_⟩
        simp only [coeffValue,List.length_cons,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,
          List.get_cons_zero,List.get_cons_succ]
        change hp.length • p + coeffValue ps.get k=l.sum
        have hh := congrArg List.sum hRep
        rw [List.sum_replicate] at hh
        rw [hK,←hPart,hh]
      · rintro ⟨k,rfl⟩
        change Fin (ps.length+1)→ℕ at k
        let c (i : Fin ps.length) := k i.succ
        obtain ⟨l,hL,hM⟩ := (ih (coeffValue ps.get c)).mpr ⟨c,rfl⟩
        refine ⟨List.replicate (k 0) p ++ l,fun q hq => ?_,?_⟩
        · rcases List.mem_append.mp hq with hl|hr
          · exact List.mem_cons.mpr (.inl (List.eq_of_mem_replicate hl))
          · exact List.mem_cons.mpr (.inr (hL q hr))
        · simp only [List.sum_append,List.sum_replicate,hM,coeffValue,List.length_cons,Fin.sum_univ_succ,
            List.get_cons_zero,List.get_cons_succ]
          rfl
  constructor
  · rintro ⟨l,hl,hv⟩
    obtain ⟨k,hK⟩ := (core _ l.sum).mp ⟨l,hl,rfl⟩
    exact ⟨k,by rw [hK,hv]⟩
  · rintro ⟨k,hK⟩
    obtain ⟨l,hl,hM⟩ := (core _ (coeffValue C.periods.get k)).mpr ⟨k,rfl⟩
    exact ⟨l,hl,by rw [hM,hK]⟩

end P13.Parikh
