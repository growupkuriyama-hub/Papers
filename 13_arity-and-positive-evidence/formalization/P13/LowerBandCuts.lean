import P13.LowerClippedBand
import P13.LowerSourceDifference

/-! Bounds on common literal cuts from the first and last differing
source symbols. At the left cut the first tag has not fully passed;
at the right cut the last tag has not fully passed. -/
namespace P13.Lower
open P11.FixedTyping.LowerEncodedMarkers (segment_lookup)
open FreeMonoid

variable {A : Type*}

theorem common_prefix_stops {a b xi L R p x y z : Word A}
    {xs ys : List Source} (he : a.length=b.length) (hne : a≠b)
    (hX : 0<xs.length) (hY : 0<ys.length)
    (hFirst : xs[0]≠ys[0])
    (hU : L*encode a b xi xs*R=p*x*z)
    (hV : L*encode a b xi ys*R=p*y*z) :
    p.length<L.length+(2*xi.length+12+5)*a.length := by
  let t := (2*xi.length+12+2)*a.length
  have ht : t+3*a.length=(2*xi.length+12+5)*a.length := by
    simp only [t,Nat.add_mul]; omega
  apply Nat.lt_of_not_ge
  intro hp
  apply hFirst
  apply visible_tag he hne (q:=t) (.inl rfl)
  intro i hi
  have hK : t+i<width a xi := by simp only [t,width,Nat.add_mul] at *; omega
  have get {ws : List Source} {mid : Word A} (hW : 0<ws.length)
      (hw : L*encode a b xi ws*R=p*mid*z) :
      (code a b xi ws[0]).toList[t+i]?=p.toList[L.length+(t+i)]? := by
    have hEn : t+i<(encode a b xi ws).length := by
      rw [encode_length he]
      exact hK.trans_le (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (width a xi) hW)
    have hL := segment_lookup L (encode a b xi ws) R hEn
    have hP : L.length+(t+i)<p.length := by omega
    have hQ := segment_lookup 1 p (mid*z) hP
    rw [hw] at hL
    simp only [one_mul,length_one,Nat.zero_add,←mul_assoc] at hQ
    have hC := word_code_read he hW hK
    rw [Nat.zero_mul,Nat.zero_add] at hC
    rw [←hC,←hL,hQ]
  exact (get hX hU).trans (get hY hV).symm

theorem common_suffix_stops {a b xi L R p x y z : Word A}
    {xs ys : List Source} (he : a.length=b.length) (hne : a≠b)
    (hX : 0<xs.length) (hY : 0<ys.length)
    (hLast : xs[xs.length-1]'(by omega)≠ys[ys.length-1]'(by omega))
    (hU : L*encode a b xi xs*R=p*x*z)
    (hV : L*encode a b xi ys*R=p*y*z) :
    z.length<R.length+3*a.length := by
  let t := (2*xi.length+12+5+xi.length)*a.length
  let k := width a xi
  have ht : t+3*a.length=k := by simp only [t,k,width,Nat.add_mul]; omega
  apply Nat.lt_of_not_ge
  intro hp
  apply hLast
  apply visible_tag he hne (q:=t) (.inr rfl)
  intro i hi
  have hK : t+i<k := by omega
  let j := z.length-(R.length+3*a.length)+i
  have hj : j<z.length := by dsimp [j]; omega
  have get {ws : List Source} {mid : Word A} (hW : 0<ws.length)
      (hw : L*encode a b xi ws*R=p*mid*z) :
      (code a b xi (ws[ws.length-1]'(by omega))).toList[t+i]?=z.toList[j]? := by
    let idx := (ws.length-1)*k+(t+i)
    have hEn : idx<(encode a b xi ws).length := by
      rw [encode_length he]
      have hN : ws.length*k=(ws.length-1)*k+k := by
        calc
          _ = (ws.length-1+1)*k := congrArg (·*k) (Nat.sub_add_cancel hW).symm
          _ = _ := by rw [Nat.add_mul,Nat.one_mul]
      change idx<ws.length*k
      rw [hN]
      dsimp only [idx]
      omega
    have hL := segment_lookup L (encode a b xi ws) R hEn
    have hQ := segment_lookup (p*mid) z (1 : Word A) hj
    have hLen := congrArg FreeMonoid.length hw
    simp only [length_mul,encode_length he] at hLen
    have hN : ws.length*k=(ws.length-1)*k+k := by
      have h' : ws.length-1+1=ws.length := Nat.sub_add_cancel hW
      conv_lhs => rw [←h']
      rw [Nat.add_mul,Nat.one_mul]
    change L.length+ws.length*k+R.length=p.length+mid.length+z.length at hLen
    rw [hN] at hLen
    have hEq : L.length+idx=(p*mid).length+j := by
      rw [length_mul]
      dsimp only [idx,j]
      omega
    rw [hw,hEq] at hL
    rw [mul_one] at hQ
    have hC := word_code_read he (w:=ws) (j:=ws.length-1) (by omega) hK
    exact hC.symm.trans (hL.symm.trans hQ)
  exact (get hX hU).trans (get hY hV).symm

end P13.Lower
