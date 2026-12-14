import P13.PhysicalDivMod
import P13.LogspaceRuntime.WorkTapePacked
import Mathlib.Tactic.Ring

/-! Mixed-radix fields of the ordinal actually used by the source
configuration reduction. These are the successive quotient and
remainder values produced by the physical division command. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

open P11.Complexity.WorkTape

def activeRank {q n k : ℕ} (state : Fin q) (i : Fin (n+2)) (j : Fin (k+1)) (w : Fin (2^(k+1))) :
    Fin (size q n k) :=
  (finProdFinEquiv (state,finProdFinEquiv (i,finProdFinEquiv (j,w)))).succ.succ

theorem activeRank_decode {q n k : ℕ} (state : Fin q) (i : Fin (n+2)) (j : Fin (k+1)) (w : Fin (2^(k+1))) :
    packedCodec q n k (activeRank state i j w)=some (some (state,i,j,w)) := by
  apply (decode q n k).injective
  have H (a : Fin (size q n k)) : decode q n k (packedCodec q n k a)=codec q n k a := by
    simp [packedCodec]
  rw [H]
  have h : codec q n k (activeRank state i j w)=some (some (state,i,j,tapeCodec (k+1) w)) := by
    let ek : Fin ((k+1)*2^(k+1)) ≃ Fin (k+1)×(Fin (k+1)→Bool) :=
      finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr (tapeCodec (k+1)))
    let ei : Fin ((n+2)*((k+1)*2^(k+1))) ≃ Fin (n+2)×Fin (k+1)×(Fin (k+1)→Bool) :=
      finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr ek)
    let e : Fin (q*((n+2)*((k+1)*2^(k+1)))) ≃ Fin q×Fin (n+2)×Fin (k+1)×(Fin (k+1)→Bool) :=
      finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr ei)
    change ((finSuccEquiv _).trans (((finSuccEquiv _).trans e.optionCongr).optionCongr))
      (activeRank state i j w)=_
    simp [activeRank,e,ei,ek]
  exact h

theorem activeRank_value {q n k : ℕ} (state : Fin q) (i : Fin (n+2)) (j : Fin (k+1)) (w : Fin (2^(k+1))) :
    (activeRank state i j w).val=2+w.val+2^(k+1)*(j.val+(k+1)*(i.val+(n+2)*state.val)) := by
  change w.val+2^(k+1)*j.val+(k+1)*2^(k+1)*i.val+(n+2)*((k+1)*2^(k+1))*state.val+1+1=_
  ring

theorem activeRank_encode {q n k : ℕ} (state : Fin q) (i : Fin (n+2)) (j : Fin (k+1)) (w : Fin (2^(k+1))) :
    (packedCodec q n k).symm (some (some (state,i,j,w)))=activeRank state i j w := by
  apply (packedCodec q n k).injective
  rw [Equiv.apply_symm_apply,activeRank_decode]

theorem quotient_remainder_radix (base x d : ℕ) (hx : x<base) :
    (x+base*d)%base=x ∧ (x+base*d)/base=d := by
  constructor
  · exact (Nat.add_mul_mod_self_left x base d).trans (Nat.mod_eq_of_lt hx)
  · rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hx,Nat.zero_add]

theorem activeRank_divmod {q n k : ℕ} (state : Fin q) (i : Fin (n+2)) (j : Fin (k+1)) (w : Fin (2^(k+1))) :
    let parse := (activeRank state i j w).val-2
    let r₁ := parse/2^(k+1)
    let r₂ := r₁/(k+1)
    parse%2^(k+1)=w.val ∧ r₁%(k+1)=j.val ∧ r₂%(n+2)=i.val ∧ r₂/(n+2)=state.val := by
  have h : (activeRank state i j w).val-2=w.val+2^(k+1)*(j.val+(k+1)*(i.val+(n+2)*state.val)) := by
    rw [activeRank_value]
    omega
  have H := quotient_remainder_radix _ _ (j.val+(k+1)*(i.val+(n+2)*state.val)) w.isLt
  have H₁ := quotient_remainder_radix _ _ (i.val+(n+2)*state.val) j.isLt
  have H₂ := quotient_remainder_radix _ _ state.val i.isLt
  simp only [h,H.1,H.2,H₁.1,H₁.2,H₂.1,H₂.2,and_self]

end P13.Diagnostics.Indexed.PhysicalAdapter
