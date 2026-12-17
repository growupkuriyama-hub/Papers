import P11.CFGLogTypeRepresentatives
import Mathlib.Tactic.Ring

/-! Quantitative assembly of the one-product and minimum-ideal bounds.
The two raw measurements are kept separate: a linear label budget
and a quadratic ordinary-thickness budget. -/
namespace P11.FixedTyping.AlignedBlocks

open BinaryCFG BinaryCFG.LiteralExtension

/-- If the positive grammar's number of labels is at most a*b and
its ordinary thickness at most t₀*b², then the actual witness bound
has degree 3d_s+2 in b. The final two sample degrees are separate. -/
theorem logAllTypesCost_degree (alphabet states r D idealSize a t₀ : ℕ) :
    ∃ c : ℕ, ∀ b N T : ℕ, 1 ≤ b → N ≤ a*b → T ≤ t₀*b^2 →
      logAllTypesCost alphabet states r D N T idealSize ≤
        c*b^(3*manuscriptSentinelDegree states+2) := by
  let d := manuscriptSentinelDegree states
  let α := a*(sliceStateCap alphabet D)^2
  let β := 4*D + (1+2*(5*D)*a*((4*D+4)*D)^2)*t₀
  let P := outsideRunCoverBound (states+1) r
  obtain ⟨c,hc⟩ := manySentinelCostLog_degree states r (states+1)
  let c₁ := c*(α+β+2)^d
  let c₂ := (1+2*P*(α*(states+1)))*(1+c₁)
  let c₃ := t₀ + D*c₂+D
  let c₄ := (1+4*idealSize^2*(a*(states+1)))*c₃
  refine ⟨c₄,?_⟩
  intro b N T hb hn ht
  let n := N*(sliceStateCap alphabet D)^2
  let t := sliceBound D D N T
  have hb₃ : b^2 ≤ b^3 := Nat.pow_le_pow_right hb (by decide)
  have hb₁ : b ≤ b^3 := by
    simpa using Nat.pow_le_pow_right hb (show 1 ≤ 3 by decide)
  have h3 : 1 ≤ b^3 := hb.trans hb₁
  have hN : n ≤ α*b := (Nat.mul_le_mul_right _ hn).trans_eq (by dsimp [α]; ac_rfl)
  have hT : t ≤ β*b^3 := by
    have h := Nat.mul_le_mul_right (((4*D+4)*D)^2) (Nat.mul_le_mul_left (2*(5*D)) hn)
    have h' : (1+2*(5*D)*N*((4*D+4)*D)^2) ≤ (1+2*(5*D)*a*((4*D+4)*D)^2)*b := by
      rw [Nat.add_mul 1 _ b,Nat.one_mul]
      have h₀ : (2*(5*D)*(a*b)*((4*D+4)*D)^2) = (2*(5*D)*a*((4*D+4)*D)^2)*b := by ring
      rw [h₀] at h
      omega
    change max (4*D) ((1+2*(5*D)*N*((4*D+4)*D)^2)*T) ≤ _
    apply max_le
    · have h' := Nat.mul_le_mul_left (4*D) h3
      dsimp [β]
      rw [Nat.add_mul (4*D) _ (b^3)]
      omega
    · have hprod := Nat.mul_le_mul h' ht
      have he : ((1+2*(5*D)*a*((4*D+4)*D)^2)*b)*(t₀*b^2) =
          ((1+2*(5*D)*a*((4*D+4)*D)^2)*t₀)*b^3 := by ring
      rw [he] at hprod
      dsimp [β]
      rw [Nat.add_mul (4*D) _ (b^3)]
      omega
  have hsum : n+t+2 ≤ (α+β+2)*b^3 := by
    have hα := hN.trans (Nat.mul_le_mul_left α hb₁)
    have h₂ := Nat.mul_le_mul_left 2 h3
    simp only [Nat.mul_one] at h₂
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have hsent : manySentinelCostLog states r (states+1) n t ≤ c₁*b^(3*d) := by
    apply (hc n t).trans
    have h := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsum d)
    rw [mul_pow, ←pow_mul, ←Nat.mul_assoc] at h
    exact h
  have hP : logSliceCost alphabet states r D N T ≤ c₂*b^(3*d+1) := by
    have hfac : 1+2*P*(n*(states+1)) ≤ (1+2*P*(α*(states+1)))*b := by
      have h := Nat.mul_le_mul_left (2*P) (Nat.mul_le_mul_right (states+1) hN)
      rw [Nat.add_mul,Nat.one_mul]
      have he : (2*P)*(α*b*(states+1)) = (2*P*(α*(states+1)))*b := by ac_rfl
      rw [he] at h
      omega
    have hB : 1 ≤ b^(3*d) := by simpa using Nat.pow_le_pow_left hb (3*d)
    have hcost : max 1 (manySentinelCostLog states r (states+1) n t) ≤ (1+c₁)*b^(3*d) := by
      rw [Nat.add_mul,Nat.one_mul]
      exact max_le (hB.trans (Nat.le_add_right _ _)) (hsent.trans (Nat.le_add_left _ _))
    exact (Nat.mul_le_mul hfac hcost).trans_eq (by dsimp [c₂]; rw [pow_succ]; ac_rfl)
  have hd : 1 ≤ d := by dsimp [d,manuscriptSentinelDegree]; omega
  have hpow : b^2 ≤ b^(3*d+1) := Nat.pow_le_pow_right hb (by omega)
  have h1 : 1 ≤ b^(3*d+1) := by simpa using Nat.pow_le_pow_left hb (3*d+1)
  have hsmall : max T (D*logSliceCost alphabet states r D N T+D) ≤ c₃*b^(3*d+1) := by
    dsimp [c₃]
    rw [Nat.add_mul,Nat.add_mul]
    have hT' := ht.trans (Nat.mul_le_mul_left _ hpow)
    have hD := Nat.mul_le_mul_left D hP
    have hD' := Nat.mul_le_mul_left D h1
    rw [← Nat.mul_assoc] at hD
    simp only [Nat.mul_one] at hD'
    exact max_le (by omega) (by omega)
  change minimumCost N (states+1) idealSize (max T (D*logSliceCost alphabet states r D N T+D)) ≤ _
  unfold minimumCost
  have hfac : 1+4*idealSize^2*(N*(states+1)) ≤ (1+4*idealSize^2*(a*(states+1)))*b := by
    have h := Nat.mul_le_mul_left (4*idealSize^2) (Nat.mul_le_mul_right (states+1) hn)
    have he : (4*idealSize^2)*(a*b*(states+1)) = (4*idealSize^2*(a*(states+1)))*b := by ac_rfl
    rw [he] at h
    rw [Nat.add_mul,Nat.one_mul]
    omega
  exact (Nat.mul_le_mul hfac hsmall).trans_eq
    (by dsimp [c₄]; rw [pow_succ b (3*d+1)]; ac_rfl)

end P11.FixedTyping.AlignedBlocks
