import P13.IntervalMergeGrammar
import P13.FanOneSize

/-! The normalization never increases size of an individual rule.
The count really is the rank, one production, letters, and all
variable occurrences; no extra right-side slots are inserted. -/
namespace P13.IntervalMerge
open P13.MCFG Native
variable {A J X : Type*} [DecidableEq J]

theorem numberRows_symbol_count (c : J→ℕ) (ps : List (List (Run A J X))) :
    (numberRows c ps).flatten.length=ps.flatten.length := by
  rw [numberRows_flatten,number_len]

theorem variable_letter_count {r : ℕ} {fan : Fin r→ℕ} (xs : List (Symbol A fan)) :
    letters xs+(readVars xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp only [letters,readVars,List.length_cons] <;> omega

theorem native_rule_symbols {r d : ℕ} {fan : Fin r→ℕ} (u : Rule A d fan) (b : Cuts d)
    (hd : 0<d) (ho : u.Ordered) (hf : ∀ j,0<fan j) :
    (List.ofFn (nativeRule u b hd ho hf).body).flatten.length≤(List.ofFn u.body).flatten.length := by
  have h : (widthOf b).sum=(inputRows u).length := by
    rw [widthOf_sum b hd,inputRows,List.length_map,List.length_ofFn]
  change (List.ofFn (nativeBody u b (childFan_pos u b hd ho hf))).flatten.length≤_
  rw [nativeBody_flat,List.length_map,numbered,numberRows_symbol_count,runs]
  exact (mergeRows_weight (widthOf b) (inputRows u) h).trans_eq (by rw [input_flatten,List.length_map])

namespace Whole
open P13.MCFG.FanOne
variable {A N : Type*} {G : Grammar A N}

theorem lift_rule_cost (O : OrderedOnly G) {X : N} (b : Cuts (G.fan X))
    (r : Shape A N G.fan X) (hr : r∈G.rules X) :
    ruleCost (H:=grammar G O) ⟨⟨X,b⟩,liftShape G b r (O X r hr)⟩≤ruleCost (H:=G) ⟨X,r⟩ := by
  have h := native_rule_symbols r.template b (G.fan_pos X) (O X r hr) (fun j => G.fan_pos (r.child j))
  have hCast {r d : ℕ} {f f' : Fin r→ℕ} (he : f=f') (q : Rule A d f) :
      (List.ofFn (he ▸ q : Rule A d f').body).flatten.length=(List.ofFn q.body).flatten.length := by
    subst f'
    rfl
  have hL : (List.ofFn (liftShape G b r (O X r hr)).template.body).flatten.length≤
      (List.ofFn r.template.body).flatten.length :=
    (hCast _ _).trans_le h
  change 1+r.rank+letters (List.ofFn (liftShape G b r (O X r hr)).template.body).flatten+
    (readVars (List.ofFn (liftShape G b r (O X r hr)).template.body).flatten).length≤
      1+r.rank+letters (List.ofFn r.template.body).flatten+(readVars (List.ofFn r.template.body).flatten).length
  have hB := variable_letter_count (List.ofFn (liftShape G b r (O X r hr)).template.body).flatten
  have hU := variable_letter_count (List.ofFn r.template.body).flatten
  omega

end Whole
end P13.IntervalMerge
