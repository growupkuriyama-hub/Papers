import P13.DiagonalFamilyBudget
import P13.DiagonalFamilyExchange
import P13.Stage5ConsecutiveFamily

/-! The full one-decrease argument of the diagonal estimate: a
power in a shortest typed parse is bounded up to its language
period, without any premise about a prechosen virtual family. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} [Semigroup S] [Fintype S] [Fintype N] [DecidableEq N]
    {G : BinaryCFG N A} {X Z : N} {p : Parse G X}

def diagonalPowerConstant (b m r : ℕ) : ℕ :=
  3*diagonalCountConstant b r (diagonalDisplayConstant b m r) m+2

/-- Consecutive groups need no unused buffer between them. On the
dense branch, their increased count lets us keep the old upper
constant for the mean width (and therefore for the final bound). -/
theorem old_batch_count_le_consecutive (n m : ℕ) (many : m+2≤n) :
    n/(m+2)≤(n-1)/(m+1) := by
  let k := n/(m+2)
  have hpos : 0<k := Nat.div_pos many (by omega)
  have hmul : k*(m+2)≤n := Nat.div_mul_le_self n (m+2)
  change k≤(n-1)/(m+1)
  apply (Nat.le_div_iff_mul_le (by omega)).2
  rw [show m+2=(m+1)+1 by omega,Nat.mul_add,Nat.mul_one] at hmul
  omega

theorem diagonal_power_bound (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (hF : FibreCondition K s) (hSub : SubOne G.lang s)
    (best : p.typedShortest (extendTyping s)) (a : PosWord A) (idem : s a*s a=s a)
    {pre post : List A} {R T : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a)
    (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (outer : ParseContext G X Z) (hZ : Z∈G.initial) (short : ShortChoice G T) (hT : 0<T) :
    let P := (2*p.height+1+Fintype.card N)*T
    R≤diagonalPowerConstant a.val.length (Fintype.card S).factorial (siteQuota S)*
      (Fintype.card N)^2*T*P^2 := by
  let Ns := Fintype.card N
  let b := a.val.length
  let m := (Fintype.card S).factorial
  let r := siteQuota S
  let γ := diagonalDisplayConstant b m r
  let H := (2*p.height+1)*T
  let P := (2*p.height+1+Ns)*T
  let E := 2*H+Ns*T
  let U := R/3
  have hU : 3*U≤R := by simpa only [U,Nat.mul_comm] using Nat.div_mul_le_self R 3
  letI : Nonempty N := ⟨X⟩
  have hN : 0<Ns := Fintype.card_pos
  have hP : 0<P := Nat.mul_pos (by omega) hT
  have hH : H≤P := Nat.mul_le_mul_right T (Nat.le_add_right _ _)
  have hh : p.height≤P := by
    have hh' : p.height≤2*p.height+1+Ns := by omega
    exact hh'.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*p.height+1+Ns) hT)
  have hE : E≤2*P := by
    have hp : P=H+Ns*T := Nat.add_mul _ _ _
    change 2*H+Ns*T≤2*P
    omega
  have finish (n k : ℕ) (dense : U-4<(2*Ns*b^2*n+2*p.height+1)*(2*T+2))
      (grouped : n≤(m+2)*(2*k+1))
      (bound : k≤r+9*r.choose 3*Ns*(5*(γ*P)+E+1)^2) :
      R≤diagonalPowerConstant b m r*Ns^2*T*P^2 :=
    diagonal_count_bound hN hP hT hh hE rfl dense grouped bound
  have sparse (hs : U-4<(2*p.height+1)*(2*T+2)) :
      R≤diagonalPowerConstant b m r*Ns^2*T*P^2 := by
    apply finish 0 0
    · simpa only [Nat.mul_zero,Nat.zero_add] using hs
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  by_cases hu : 5≤U
  · obtain hFew | ⟨g,hDense⟩ :=
      diagonal_source_sites p outer hZ a s hSub idem hWord hR hu hU short hT
    · exact sparse hFew
    · by_cases hMany : m+2≤g.frames.length
      · obtain ⟨n,_,hCnt,hc⟩ :=
          Stage5.consecutive_family_exchange g K s onto hF hSub best idem hWord hU hR outer hZ short hMany
        let k := (g.frames.length-1)/(m+1)
        let W := 2*(U/k+1)
        have hOld : 0<g.frames.length/(m+2) := Nat.div_pos hMany (by omega)
        have hNew : g.frames.length/(m+2)≤k :=
          old_batch_count_le_consecutive g.frames.length m hMany
        have hW : W≤diagonalWidthConstant b m*P := by
          exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.div_le_div_left hNew hOld) 1)).trans
            (diagonal_width_bound hT hMany hDense)
        have hdsp : r*(W*b+H)≤γ*P := by
          have h := diagonal_display_bound (r:=r) (z:=0) hW (Nat.zero_le _) hH
          simpa only [Nat.zero_add,Nat.add_comm] using h
        change n≤r+9*r.choose 3*Ns*(5*(r*(W*b+H))+E+1)^2 at hc
        apply finish _ _ hDense (hCnt.trans (Nat.mul_le_mul_right _ (by omega)))
        exact hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hdsp) E) 1) 2)) _)
      · apply finish g.frames.length 0 hDense
        · simpa only [Nat.mul_zero,Nat.zero_add,Nat.mul_one] using (Nat.le_of_lt (Nat.lt_of_not_ge hMany))
        · exact Nat.zero_le _
  · exact sparse (by
      have hz : U-4=0 := by omega
      rw [hz]
      exact Nat.mul_pos (by omega) (by omega))

end P13.OneHole
