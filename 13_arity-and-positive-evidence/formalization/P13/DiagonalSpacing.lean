import P13.DiagonalMinimalImage
import P13.DistributionalChange
import P13.AlignedSiteChange

/-! Compare the same short replacement installed at either of
two equally wide, disjoint protected sites. The old copies
between them are determined by their real source coordinates. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} [Semigroup S] {G : BinaryCFG N A} {X Y Z : N}
variable {p : Parse G X}

theorem guarded_site_commutes (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s)
    (a z : PosWord A) (idem : s a*s a=s a)
    (heL : s a*s z=s z) (heR : s z*s a=s z)
    {pre post : List A} {R : ℕ} (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (l r : GuardedFrame p Y a.val.toList R pre.length) (alt : Parse G Y)
    (hL : paddedReplacement l.frame alt=z.val.toList)
    (hR : paddedReplacement r.frame alt=z.val.toList)
    (i j w : ℕ) (hw : 0<w) (hSep : i+w≤j) (hFit : j+w≤R)
    (hLL : l.lo=pre.length+i*a.val.length) (hLR : l.hi=pre.length+(i+w)*a.val.length)
    (hRL : r.lo=pre.length+j*a.val.length) (hRR : r.hi=pre.length+(j+w)*a.val.length)
    (outer : ParseContext G X Z) (hInit : Z∈G.initial) {T : ℕ} (short : ShortChoice G T) :
    WordDist G.lang (z.val*a.val^(j-i)) (a.val^(j-i)*z.val) := by
  let b := a.val.length
  have ha : 0<b := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  have hO₁ : l.lo≤l.hi := by rw [hLL,hLR]; gcongr; exact Nat.le_add_right _ _
  have hO₂ : r.lo≤r.hi := by rw [hRL,hRR]; gcongr; exact Nat.le_add_right _ _
  have hRange : l.lo≤r.hi := by
    rw [hLL,hRR]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hTail : l.hi≤r.hi := by
    rw [hLR,hRR]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hHead : l.lo≤r.lo := by
    rw [hLL,hRL]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  let d₁ := (l.changeAt alt).append (ParseChange.unchanged p l.hi r.hi) hO₁ hTail
  let d₂ := (ParseChange.unchanged p l.lo r.lo).append (r.changeAt alt) hHead hO₂
  have hA₁ : (ParseChange.unchanged p l.hi r.hi).factor=powerWord a.val.toList (j-i) := by
    rw [hLR,hRR]
    have hE : i+w+(j-i)=j+w := by omega
    rw [←hE]
    exact unchanged_aligned_power p pre a.val.toList post R (i+w) (j-i) hWord (by omega)
  have hA₂ : (ParseChange.unchanged p l.lo r.lo).factor=powerWord a.val.toList (j-i) := by
    rw [hLL,hRL]
    have hh := unchanged_aligned_power p pre a.val.toList post R i (j-i) hWord (by omega)
    rwa [Nat.add_sub_of_le (show i≤j by omega)] at hh
  have hD₁ : FreeMonoid.ofList d₁.factor=z.val*a.val^(j-i) := by
    simp only [d₁,ParseChange.factor_append,l.changeAt_factor alt ha rfl hWord,hA₁,hL,
      FreeMonoid.ofList_append,powerWord_ofList,FreeMonoid.ofList_toList]
  have hD₂ : FreeMonoid.ofList d₂.factor=a.val^(j-i)*z.val := by
    simp only [d₂,ParseChange.factor_append,r.changeAt_factor alt ha rfl hWord,hA₂,hR,
      FreeMonoid.ofList_append,powerWord_ofList,FreeMonoid.ofList_toList]
  have hPow : ∀ n>0, extendTyping s (a.val^n)=(s a : WithOne S) := by
    intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [map_pow,extendTyping_pos]
    induction k with
    | zero => exact pow_one _
    | succ k ih => rw [pow_succ,ih (Nat.succ_pos _),←WithOne.coe_mul,idem]
  have hTy : extendTyping s (z.val*a.val^(j-i))=extendTyping s (a.val^(j-i)*z.val) := by
    rw [map_mul,map_mul,extendTyping_pos,hPow _ (by omega),←WithOne.coe_mul,←WithOne.coe_mul,heL,heR]
  apply wordSubst_extendTyping hSub hTy
  have h₁ := d₁.factor_mem_in_context outer hInit short hRange
  have h₂ := d₂.factor_mem_in_context outer hInit short hRange
  rw [hD₁] at h₁
  rw [hD₂] at h₂
  exact ⟨_,_,h₁,h₂⟩

end P13.OneHole
