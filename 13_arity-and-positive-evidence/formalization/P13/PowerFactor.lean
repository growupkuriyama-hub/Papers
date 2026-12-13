import P13.AlignedSiteChange

/-! A literal factor of a power has two bounded fringe words and
one aligned power. Using the next strictly later boundary keeps
the empty-interior case uniform (the fringe budget is 2|a|). -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.LocalPeriod

variable {A : Type*}

theorem factor_of_power {a l w r : List A} {R : ℕ}
    (ha : 0<a.length) (h : powerWord a R=l++w++r) :
    ∃ u v : List A, ∃ k : ℕ, w=u++powerWord a k++v ∧
      u.length+v.length≤2*a.length ∧ k≤R := by
  let b := a.length
  let s := l.length
  let e := l.length+w.length
  let i := s/b+1
  let j := e/b
  have hS : s < i*b ∧ i*b≤s+b := by
    have hD : s%b+(s/b)*b=s := by simpa only [Nat.mul_comm b] using Nat.mod_add_div s b
    have hM : s%b<b := Nat.mod_lt s ha
    dsimp only [i]
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hE : j*b≤e ∧ e<j*b+b := by
    have hD : e%b+j*b=e := by simpa only [j,Nat.mul_comm b] using Nat.mod_add_div e b
    have hM : e%b<b := Nat.mod_lt e ha
    omega
  have hEnd : e≤R*b := by
    have hLen := congrArg List.length h
    rw [powerWord_length,List.length_append,List.length_append] at hLen
    change R*b=e+r.length at hLen
    omega
  by_cases hse : i≤j
  · let u := slice (powerWord a R) s (i*b-s)
    let v := slice (powerWord a R) (j*b) (e-j*b)
    have hi : s ≤ i*b := hS.1.le
    have hij : i*b≤j*b := Nat.mul_le_mul_right b hse
    have hjR : j≤R := Nat.le_of_mul_le_mul_right (hE.1.trans hEnd) ha
    have hMid := slice_aligned_power a i (j-i) R (by omega)
    rw [Nat.sub_mul] at hMid
    have hJoin :=
      slice_chain (powerWord a R) hi (hij.trans hE.1)
    have hJoin' := slice_chain (powerWord a R) hij hE.1
    have hW : slice (powerWord a R) s (e-s)=w := by
      rw [show e-s=w.length by dsimp only [e,s]; omega]
      change slice (powerWord a R) l.length w.length=w
      rw [h,List.append_assoc,slice,List.drop_left,List.take_left]
    have hRe : w=u++powerWord a (j-i)++v := by
      change w=u++powerWord a (j-i)++v
      change slice (powerWord a R) s (i*b-s)++slice (powerWord a R) (i*b) (e-i*b)=_ at hJoin
      rw [←hJoin',hMid,hW] at hJoin
      simpa only [u,v,List.append_assoc] using hJoin.symm
    refine ⟨u,v,j-i,hRe,?_,(Nat.sub_le _ _).trans hjR⟩
    have hu : u.length≤ i*b-s := List.length_take_le _ _
    have hv : v.length≤e-j*b := List.length_take_le _ _
    omega
  · have hlt : j < i := Nat.lt_of_not_ge hse
    have hMul : j*b≤ i*b := Nat.mul_le_mul_right b hlt.le
    have hSmall : w.length≤2*b := by
      dsimp only [e,s] at hE hS
      omega
    exact ⟨w,[],0,by simp [powerWord],by simpa only [List.length_nil,Nat.add_zero] using hSmall,Nat.zero_le _⟩

end P13.OneHole
