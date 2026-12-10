import KuriyamaMathlib.Paper09.FrameTotalLowerBound
import KuriyamaMathlib.Paper09.ObservationDuality

/-! Squared integer form of the j=1 frame total lower bound.
We use the uniform bound frameLength C - 1 instead of computing an
explicit maximum; this is enough for the exact total length inequality.
The production charge handles the case of an entirely empty frame family. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
open scoped BigOperators
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

theorem frame_length_charge [Fintype N] (C : N → Finset (Context α))
    (A : N) (c : Context α) (hc : c ∈ C A) :
    c.1.length+c.2.length+1 ≤ frameLength C := by
  classical
  have h₁ : c.1.length+c.2.length+1 ≤
      ∑ e ∈ C A, (e.1.length+e.2.length+1) :=
    Finset.single_le_sum (f := fun e => e.1.length+e.2.length+1)
      (fun _ _ => Nat.zero_le _) hc
  have h₂ : (∑ e ∈ C A, (e.1.length+e.2.length+1)) ≤ frameLength C := by
    unfold frameLength
    exact Finset.single_le_sum (f := fun B => ∑ e ∈ C B, (e.1.length+e.2.length+1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ A)
  exact h₁.trans h₂

theorem productionLength_eq_rhs_add_card (P : Finset (N × List (MixedSymbol N α))) :
    productionLength P = (∑ p ∈ P,p.2.length) + P.card := by
  unfold productionLength
  rw [Finset.sum_add_distrib]
  simp

namespace BracketedDoubling

theorem frame_total_length_squared [Fintype N]
    (R : MixedRules N Letter) (I : Set N)
    (obs : Word Letter → M) (τ : N → M) (C : N → Finset (Context Letter))
    (d : Nat) (hL : grammarLanguage R I = deletedLanguage (1+d))
    (hC : SoundPrefixedPoint R I
      (fun A => exemplars (grammarLanguage R I) (↑(C A) : Set (Context Letter)) ∩ fiber obs (τ A)))
    (mul : M → M → M) (happend : ∀ x y, obs (x++y) = mul (obs x) (obs y))
    (hType : obs (singleMarkWord 0) = obs (cleanWord 1))
    (P : Finset (N × List (MixedSymbol N Letter)))
    (hP : ∀ A rhs, R A rhs → (A,rhs) ∈ P) :
    2^(1+d) ≤ (productionLength P+frameLength C)^2 := by
  classical
  let ell := frameLength C - 1
  have hLen : ∀ A c, c ∈ (↑(C A) : Set (Context Letter)) →
      c.1.length+c.2.length ≤ ell := by
    intro A c hc
    have hh := frame_length_charge C A c hc
    dsimp [ell]
    omega
  have hb := frame_production_lower_bound R I obs τ (fun A => ↑(C A))
    0 d ell hL hC hLen mul happend hType P hP
  have hb' : 2^d ≤ (∑ p ∈ P,p.2.length)*2*(ell+1) := by simpa using hb
  have hPne : 1 ≤ P.card := by
    have hw : markedPathWord 0 (List.replicate d false) ∈ grammarLanguage R I := by
      rw [hL]
      simpa using markedPathWord_mem 0 (List.replicate d false)
    obtain ⟨A,hA,hw⟩ := hw
    obtain ⟨k,⟨rhs,hr,_⟩,_⟩ := minimum_node_cost R A _ hw
    exact Finset.card_pos.mpr ⟨(A,rhs),hP A rhs hr⟩
  have hbudget : (∑ p ∈ P,p.2.length)+(ell+1) ≤ productionLength P+frameLength C := by
    rw [productionLength_eq_rhs_add_card]
    dsimp [ell]
    omega
  let a := ∑ p ∈ P,p.2.length
  let b := ell+1
  let t := productionLength P+frameLength C
  have hbound : 2^d ≤ a*2*b := hb'
  have hsum : a+b ≤ t := hbudget
  have hi : ((2:Nat)^d : Int) ≤ (a:Int)*2*(b:Int) := by exact_mod_cast hbound
  have hj : (a:Int)+(b:Int) ≤ (t:Int) := by exact_mod_cast hsum
  have hnn : 0 ≤ (a:Int)+(b:Int) := by positivity
  have hnt : 0 ≤ (t:Int) := by positivity
  have hk : 2*((2:Nat)^d : Int) ≤ (t:Int)^2 := by
    nlinarith [sq_nonneg ((a:Int)-(b:Int)),
      mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ (t:Int)+((a:Int)+(b:Int)) by omega)]
  have hn : 2*2^d ≤ t^2 := by exact_mod_cast hk
  rw [Nat.add_comm 1 d,pow_succ,Nat.mul_comm]
  exact hn

theorem untyped_frame_total_length_squared [Fintype N]
    (R : MixedRules N Letter) (I : Set N) (C : N → Finset (Context Letter))
    (d : Nat) (hL : grammarLanguage R I = deletedLanguage (1+d))
    (hC : SoundPrefixedPoint R I
      (fun A => exemplars (grammarLanguage R I) (↑(C A) : Set (Context Letter))))
    (P : Finset (N × List (MixedSymbol N Letter)))
    (hP : ∀ A rhs, R A rhs → (A,rhs) ∈ P) :
    2^(1+d) ≤ (productionLength P+frameLength C)^2 := by
  apply frame_total_length_squared R I (forgetObservation : Word Letter → Unit)
    (fun _ => ()) C d hL _ (fun _ _ => ()) (fun _ _ => rfl) rfl P hP
  simpa only [forget_fiber,Set.inter_univ] using hC

end BracketedDoubling
end KuriyamaMathlib
