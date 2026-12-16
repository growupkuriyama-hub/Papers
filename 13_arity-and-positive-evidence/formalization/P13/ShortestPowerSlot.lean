import P13.OneHoleDecomposition
import P13.Stage5NestedWindow
import P13.ShortPairLocalPeriod

/-! In a distributionally shortest tested slot, a residue
replacement cannot decrease length. Thus its actual recorded
power lies at or below the least positive return cutoff. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S T : Type*} {G : BinaryCFG N A} [Semigroup S] [Fintype S]
variable [Semigroup T] [Fintype N] [DecidableEq N]

def SlotMinimum (t : PosWord A →ₙ* T) (L : Set (Word A)) (w : Word A) : Prop :=
  ∀ v, WordDist L w v → extendTyping t v=extendTyping t w → w.length≤v.length

theorem word_length_pow (a : Word A) (n : ℕ) : (a^n).length=n*a.length := by
  induction n with
  | zero => simp only [pow_zero,FreeMonoid.length_one,Nat.zero_mul]
  | succ n ih => rw [pow_succ,FreeMonoid.length_mul,ih,Nat.succ_mul]

theorem power_inside_shortest {L : Set (Word A)} (t : PosWord A →ₙ* T)
    (u v : Word A) (a : PosWord A) (hT : t a*t a=t a)
    {n : ℕ} (hn : 0<n) (hMin : SlotMinimum t L (u*a.val^n*v)) :
    (n : WithTop ℕ)≤period L a := by
  obtain ⟨j,_,hBound,hDist,hTest⟩ := replace_slot_power t a hT hn u v (L:=L)
  have hMin' := hMin _ hDist hTest
  simp only [FreeMonoid.length_mul,word_length_pow] at hMin'
  have hLen : n*a.val.length≤j*a.val.length := by omega
  have hb : 0<a.val.length := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  have hj : n≤j := Nat.le_of_mul_le_mul_right hLen hb
  exact (WithTop.coe_le_coe.mpr hj).trans (hBound.trans (min_le_right _ _))

theorem local_power_in_slot {X Z : N} (p : Parse G X) (C : ParseContext G X Z) (hZ : Z∈G.initial)
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (hSub : SubOne G.lang s)
    (u v pre post : Word A) (a : PosWord A) (hS : s a*s a=s a) (hT : t a*t a=t a)
    {n τ : ℕ} (hn : 0<n) (short : ShortChoice G τ) (hτ : 0<τ)
    (hW : FreeMonoid.ofList p.yield=pre*(u*a.val^n*v)*post)
    (hMin : SlotMinimum t G.lang (u*a.val^n*v)) :
    let P := (2*p.height+1+Fintype.card N)*τ
    let ℓ := (possibleImageRanks (s a)).card
    let M := descentMultiplier a.val.length (siteQuota S) (nextGamma a.val.length (siteQuota S) (shortLevel a.val.length ℓ))
    n<2*(M*(Fintype.card N)^2*P^2)^ℓ := by
  have hPow : FreeMonoid.ofList (powerWord a.val.toList n)=a.val^n := by
    rw [powerWord_ofList,FreeMonoid.ofList_toList]
  have hEq : p.yield=(pre*u).toList++powerWord a.val.toList n++(v*post).toList := by
    apply FreeMonoid.ofList.injective
    rw [FreeMonoid.ofList_append,FreeMonoid.ofList_append,hW,hPow,
      FreeMonoid.ofList_toList,FreeMonoid.ofList_toList]
    simp only [mul_assoc]
  exact short_pair_local_period_bound p C hZ a s hSub hS (power_inside_shortest t u v a hT hn hMin)
    (pre*u).toList (v*post).toList hEq short hτ

end P13.OneHole
