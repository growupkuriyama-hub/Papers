import P13.PhysicalCounting.VirtualInputFeeder
import P13.PhysicalCounting.ImplicitGraphPrepare

/-! From the length of the original input we allocate one affine
logarithmic bank. It contains the two machine work tapes already
packed in columns; no allowance is made for storing a virtual word. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.ReachabilityDFA
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)

def downScale (a d : ℕ) : ℕ := d*(2*a+1)
def downShift (p s d e : ℕ) : ℕ := d*(p+2*s+5)+e
def downLimit (p a s d e N : ℕ) : ℕ :=
  downScale a d * inputBits N + downShift p s d e

theorem down_limit_bounds {p a s d e N len : ℕ}
    (hLen : len+1<2^(replayWidth p a s N)) :
    d*inputBits len+e≤downLimit p a s d e N := by
  have h := downstream_inputBits_bound hLen
  calc
    _ ≤ d*replayWidth p a s N+e := Nat.add_le_add_right (Nat.mul_le_mul_left d h) e
    _ = _ := by rw [replay_width_affine]; unfold downLimit downScale downShift; ring

def allocScale (a d : ℕ) := (2*a+1)+downScale a d+2
def allocShift (p q s d e : ℕ) := p+q+2*s+5+downShift p s d e+8
def allocExtra (p q a s d e : ℕ) := allocScale a d+allocShift p q s d e
def allocPad (a d : ℕ) := allocScale a d-1
def allocWidth (p q a s d e N : ℕ) :=
  Length.width N+allocExtra p q a s d e+Length.width N*allocPad a d

theorem alloc_width_formula (p q a s d e N : ℕ) :
    allocWidth p q a s d e N=allocScale a d*(Length.width N+1)+allocShift p q s d e := by
  have hA : 1≤allocScale a d := by unfold allocScale; omega
  have hh := congrArg (Length.width N*·) (Nat.sub_add_cancel hA)
  unfold allocWidth allocExtra allocPad
  change Length.width N*(allocScale a d-1+1)=Length.width N*allocScale a d at hh
  simp only [Nat.mul_add,Nat.mul_one] at hh
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_comm (allocScale a d) (Length.width N)]
  omega

structure AllocationOK (p q a s d e N : ℕ) : Prop where
  inputBitsFit : inputBits N<allocWidth p q a s d e N
  replayFits : replayWidth p a s N<allocWidth p q a s d e N
  upstreamFits : a*inputBits N+s+1≤allocWidth p q a s d e N
  downstreamFits : downLimit p a s d e N+1≤allocWidth p q a s d e N
  originalRadixFits : N+2<2^(allocWidth p q a s d e N)
  upstreamControlFits : max p 4≤2^(allocWidth p q a s d e N)
  downstreamControlFits : max q 3≤2^(allocWidth p q a s d e N)
  fixedSlopesFit : max a (downScale a d)<2^(allocWidth p q a s d e N)

theorem allocation_ok (p q a s d e N : ℕ) : AllocationOK p q a s d e N := by
  let W := allocWidth p q a s d e N
  let S := allocScale a d
  let T := allocShift p q s d e
  have hw : W=S*(Length.width N+1)+T := alloc_width_formula ..
  have lim (r k : ℕ) (hr : r≤S) (hk : k<T) : r*inputBits N+k<W := by
    rw [hw]
    have hm := Nat.mul_le_mul hr (implicit_input_bits_le_length N)
    omega
  have hW : T≤W := by rw [hw]; omega
  have hS : S≤W := by
    rw [hw]
    have hh := Nat.le_mul_of_pos_right S (show 0<Length.width N+1 by omega)
    omega
  have hN := lim 1 0 (by unfold S allocScale; omega) (by unfold T allocShift; omega)
  rw [Nat.one_mul,Nat.add_zero] at hN
  have hp : max p 4≤W := by unfold T allocShift at hW; omega
  have hq : max q 3≤W := by unfold T allocShift at hW; omega
  have ha : max a (downScale a d)≤W := by unfold S allocScale at hS; omega
  have up := lim a (s+1) (by unfold S allocScale; omega) (by unfold T allocShift; omega)
  have down := lim (downScale a d) (downShift p s d e+1)
    (by unfold S allocScale; omega) (by unfold T allocShift; omega)
  rw [←Nat.add_assoc] at up down
  refine ⟨hN,?_,up.le,down.le,?_,hp.trans Nat.lt_two_pow_self.le,hq.trans Nat.lt_two_pow_self.le,
    ha.trans_lt Nat.lt_two_pow_self⟩
  · rw [replay_width_affine]
    exact lim _ _ (by unfold S allocScale; omega) (by unfold T allocShift; omega)
  · exact (inputBits_covers N).trans_lt (Nat.pow_lt_pow_right (by decide) hN)

abbrev coefficientCell : Fin 128 := 53

def affinePlan (dst : Fin 128) (a k : ℕ) : List BankInstruction :=
  setBankConstant coefficientCell a ++ (setBankConstant dst k ++ [.mulAdd coefficientCell widthLo dst])

theorem affine_plan {W : ℕ} (dst : Fin 128) (a k : ℕ) (v : BankNumbers)
    (h0 : v initZero=0)
    (d0 : dst≠initZero) (dc : dst≠coefficientCell) (dw : dst≠widthLo) (ds : dst≠productScratch)
    (ha : a<2^W) (hFit : k+a*v widthLo<2^W) :
    bankPlanSafe W (affinePlan dst a k) v ∧
    bankPlanEffect (affinePlan dst a k) v=
      Function.update (Function.update (Function.update v coefficientCell a) dst (k+a*v widthLo)) productScratch 0 := by
  let vc := Function.update v coefficientCell a
  have hc0 : vc initZero=0 := h0
  have hsk : k<2^W := by omega
  have hval : (Function.update vc dst k) dst + (Function.update vc dst k) coefficientCell *
      (Function.update vc dst k) widthLo < 2^W := by
    rw [Function.update_self,Function.update_of_ne dc.symm,Function.update_of_ne dw.symm]
    exact hFit
  have hnz : (Function.update vc dst k) initZero=0 := by rwa [Function.update_of_ne d0.symm]
  rw [affinePlan,plan_safe_append,plan_effect_append,set_bank_constant_effect _ _ _ h0]
  change (_ ∧ bankPlanSafe W (setBankConstant dst k ++ _) vc) ∧
    bankPlanEffect (setBankConstant dst k ++ _) vc=_
  rw [plan_safe_append,plan_effect_append,set_bank_constant_effect _ _ _ hc0]
  refine ⟨⟨set_bank_constant_safe _ (by decide) _ _ _ h0 ha,
      set_bank_constant_safe _ d0.symm _ _ _ hc0 hsk,⟨⟨⟨d0.symm,ds.symm,by decide,dw.symm⟩,hnz,hval⟩,trivial⟩⟩,?_⟩
  simp only [bankPlanEffect,BankInstruction.effect,productNumbers,Function.update_self,
    Function.update_of_ne dc.symm,Function.update_of_ne dw.symm,Function.update_idem]
  rfl

end P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
