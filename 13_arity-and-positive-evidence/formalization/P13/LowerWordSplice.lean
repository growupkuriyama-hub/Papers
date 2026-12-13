import P13.Arity
import Mathlib.Algebra.FreeMonoid.Basic

/-! Pure free-monoid transport of an arbitrary literal cut to a
different occurrence of the same whole band. It is independent
of marker recognition and the source grammar. -/
namespace P13.Lower
open FreeMonoid

variable {A : Type*}

private theorem prefix_factor {a b x y : Word A} (he : a*x=b*y)
    (h : a.length ≤ b.length) : ∃ c, b=a*c := by
  have hu : a.toList <+: (a*x).toList := ⟨x.toList,rfl⟩
  have hv : b.toList <+: (a*x).toList := ⟨y.toList,by rw [he]; rfl⟩
  have hh : a.toList <+: b.toList := by
    rcases List.prefix_or_prefix_of_prefix hu hv with hh|hh
    · exact hh
    · have fe := hh.eq_of_length_le h
      rw [fe]
  obtain ⟨c,hc⟩ := hh
  exact ⟨ofList c,(FreeMonoid.toList.injective hc).symm⟩

private theorem suffix_factor {a b x y : Word A} (he : x*a=y*b)
    (h : a.length ≤ b.length) : ∃ c, b=c*a := by
  have hu : a.toList <:+ (x*a).toList := ⟨x.toList,rfl⟩
  have hv : b.toList <:+ (x*a).toList := ⟨y.toList,by rw [he]; rfl⟩
  have hh : a.toList <:+ b.toList := by
    rcases List.suffix_or_suffix_of_suffix hu hv with hh|hh
    · exact hh
    · have fe := hh.eq_of_length_le h
      rw [fe]
  obtain ⟨c,hc⟩ := hh
  exact ⟨ofList c,(FreeMonoid.toList.injective hc).symm⟩

private theorem prefix_equal {a b x y : Word A} (he : a*x=b*y)
    (h : a.length=b.length) : a=b := by
  obtain ⟨c,rfl⟩ := prefix_factor he h.le
  have hz : c.length=0 := by rw [length_mul] at h; omega
  rw [length_eq_zero.mp hz,mul_one]

private theorem suffix_equal {a b x y : Word A} (he : x*a=y*b)
    (h : a.length=b.length) : a=b := by
  obtain ⟨c,rfl⟩ := suffix_factor he h.le
  have hz : c.length=0 := by rw [length_mul] at h; omega
  rw [length_eq_zero.mp hz,one_mul]

private theorem cut_cancel (a b x y : Word A) (he : a*x*b=a*y*b) : x=y :=
  mul_left_cancel (mul_right_cancel he)

theorem transport_word_splice {L R L' R' X Y p q x y z t : Word A}
    (hX : L*X*R=p*x*z) (hY : L*Y*R=p*y*z) (hW : L'*X*R'=q*x*t)
    (hL : q.length+L.length=p.length+L'.length)
    (left_fit : L.length ≤ p.length+x.length)
    (right_fit : R.length ≤ z.length+x.length) :
    L'*Y*R'=q*y*t := by
  have hRx := congrArg FreeMonoid.length hX
  have hRw := congrArg FreeMonoid.length hW
  simp only [length_mul] at hRx hRw
  have hR : t.length+R.length=z.length+R'.length := by omega
  by_cases hP : p.length ≤ L.length
  · have hp : p*(x*z)=L*(X*R) := by simpa only [mul_assoc] using hX.symm
    have hq : q*(x*t)=L'*(X*R') := by simpa only [mul_assoc] using hW.symm
    obtain ⟨l,hl⟩ := prefix_factor hp hP
    obtain ⟨l',hl'⟩ := prefix_factor hq (by omega)
    by_cases hZ : z.length ≤ R.length
    · obtain ⟨r,hr⟩ := suffix_factor hX.symm hZ
      obtain ⟨r',hr'⟩ := suffix_factor hW.symm (by omega)
      rw [hl,hr] at hX hY
      rw [hl',hr'] at hW
      have hx : l*X*r=x := cut_cancel p z _ _ (by simpa only [mul_assoc] using hX)
      have hy : l*Y*r=y := cut_cancel p z _ _ (by simpa only [mul_assoc] using hY)
      have hw : l'*X*r'=x := cut_cancel q t _ _ (by simpa only [mul_assoc] using hW)
      have h1 := congrArg FreeMonoid.length hl
      have h2 := congrArg FreeMonoid.length hl'
      have h3 := congrArg FreeMonoid.length hr
      have h4 := congrArg FreeMonoid.length hr'
      simp only [length_mul] at h1 h2 h3 h4
      have el : l=l' := prefix_equal (by simpa only [mul_assoc] using hx.trans hw.symm) (by omega)
      have er : r=r' := suffix_equal (hx.trans hw.symm) (by omega)
      rw [hl',hr',←el,←er]
      simpa only [mul_assoc] using congrArg (fun u => q*u*t) hy
    · obtain ⟨r,hr⟩ := suffix_factor hX (by omega)
      obtain ⟨r',hr'⟩ := suffix_factor hW (by omega)
      rw [hl,hr] at hX hY
      rw [hl',hr'] at hW
      have hx : l*X=x*r := cut_cancel p R _ _ (by simpa only [mul_assoc] using hX)
      have hy : l*Y=y*r := cut_cancel p R _ _ (by simpa only [mul_assoc] using hY)
      have hw : l'*X=x*r' := cut_cancel q R' _ _ (by simpa only [mul_assoc] using hW)
      have h1 := congrArg FreeMonoid.length hl
      have h2 := congrArg FreeMonoid.length hl'
      simp only [length_mul] at h1 h2
      obtain ⟨v,hv⟩ := prefix_factor hx (by omega)
      obtain ⟨v',hv'⟩ := prefix_factor hw (by omega)
      have el : l=l' := prefix_equal (hv.symm.trans hv') (by omega)
      have er : r=r' := mul_left_cancel (hx.symm.trans (by simpa only [←el] using hw))
      rw [hl',hr',←el,←er]
      simpa only [mul_assoc] using congrArg (fun u => q*u*R') hy
  · have hp : L*(X*R)=p*(x*z) := by simpa only [mul_assoc] using hX
    have hq : L'*(X*R')=q*(x*t) := by simpa only [mul_assoc] using hW
    obtain ⟨l,hl⟩ := prefix_factor hp (by omega)
    obtain ⟨l',hl'⟩ := prefix_factor hq (by omega)
    by_cases hZ : z.length ≤ R.length
    · obtain ⟨r,hr⟩ := suffix_factor hX.symm hZ
      obtain ⟨r',hr'⟩ := suffix_factor hW.symm (by omega)
      rw [hl,hr] at hX hY
      rw [hl',hr'] at hW
      have hx : X*r=l*x := cut_cancel L z _ _ (by simpa only [mul_assoc] using hX)
      have hy : Y*r=l*y := cut_cancel L z _ _ (by simpa only [mul_assoc] using hY)
      have hw : X*r'=l'*x := cut_cancel L' t _ _ (by simpa only [mul_assoc] using hW)
      have h3 := congrArg FreeMonoid.length hr
      have h4 := congrArg FreeMonoid.length hr'
      simp only [length_mul] at h3 h4
      obtain ⟨v,hv⟩ := suffix_factor hx (by omega)
      obtain ⟨v',hv'⟩ := suffix_factor hw (by omega)
      have er : r=r' := suffix_equal (hv.symm.trans hv') (by omega)
      have el : l=l' := mul_right_cancel (hx.symm.trans (by simpa only [←er] using hw))
      rw [hl',hr',←el,←er]
      simpa only [mul_assoc] using congrArg (fun u => L'*u*t) hy
    · obtain ⟨r,hr⟩ := suffix_factor hX (by omega)
      obtain ⟨r',hr'⟩ := suffix_factor hW (by omega)
      rw [hl,hr] at hX hY
      rw [hl',hr'] at hW
      have hx : X=l*x*r := cut_cancel L R _ _ (by simpa only [mul_assoc] using hX)
      have hy : Y=l*y*r := cut_cancel L R _ _ (by simpa only [mul_assoc] using hY)
      have hw : X=l'*x*r' := cut_cancel L' R' _ _ (by simpa only [mul_assoc] using hW)
      have h1 := congrArg FreeMonoid.length hl
      have h2 := congrArg FreeMonoid.length hl'
      have h3 := congrArg FreeMonoid.length hr
      have h4 := congrArg FreeMonoid.length hr'
      simp only [length_mul] at h1 h2 h3 h4
      have el : l=l' := prefix_equal (by simpa only [mul_assoc] using hx.symm.trans hw) (by omega)
      have er : r=r' := suffix_equal (hx.symm.trans hw) (by omega)
      rw [hl',hr',←el,←er,hy]
      simp only [mul_assoc]

end P13.Lower
