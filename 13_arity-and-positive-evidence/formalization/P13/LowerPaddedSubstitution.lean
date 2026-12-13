import P13.LowerDestinationBand
import P13.LowerWordSplice
import P13.LowerTestWitness

/-! Lemma 6.3 on the exact padded five-token construction.
Both input cuts may lie strictly inside codewords or in the pads.
All source and literal transport is discharged, with no type filter. -/
namespace P13.Lower
open FreeMonoid SourceParser P11.FixedTyping

variable {A : Type*}

theorem padded_literal_replacement {a b xi P Q p q x y z t : Word A}
    {n : ℕ} {u v w : List Source}
    (he : a.length=b.length) (hne : a≠b) (hd : 0<a.length)
    (hPad : P.length+Q.length<xi.length*a.length)
    (hu : SrcWord n u) (hv : SrcWord n v) (hw : SrcWord n w)
    (hx : P*encode a b xi u*Q=p*x*z) (hy : P*encode a b xi v*Q=p*y*z)
    (hW : P*encode a b xi w*Q=q*x*t) :
    ∃ s, SrcWord n s ∧ P*encode a b xi s*Q=q*y*t := by
  by_cases hEq : u=v
  · subst v
    have hXY : x=y := mul_left_cancel (mul_right_cancel (hx.symm.trans hy))
    exact ⟨w,hw,hXY ▸ hW⟩
  obtain ⟨l,U,V,r,hu',hv',hFirst,hLast,hU,hV,hRepl⟩ := source_band hu hv hEq
  let L := P*encode a b xi l
  let R := encode a b xi r*Q
  have hX : L*encode a b xi U*R=p*x*z := by
    rw [hu'] at hx
    simpa only [encode_append,L,R,mul_assoc] using hx
  have hY : L*encode a b xi V*R=p*y*z := by
    rw [hv'] at hy
    simpa only [encode_append,L,R,mul_assoc] using hy
  have hFirst' : U[0]'(by omega)≠V[0]'(by omega) := by
    rw [List.head?_eq_getElem? (l:=U),List.head?_eq_getElem? (l:=V),
      List.getElem?_eq_getElem (l:=U) (by omega),List.getElem?_eq_getElem (l:=V) (by omega)] at hFirst
    exact fun h => hFirst (congrArg some h)
  have hLast' : U[U.length-1]'(by omega)≠V[V.length-1]'(by omega) := by
    rw [List.getLast?_eq_getElem? (l:=U),List.getLast?_eq_getElem? (l:=V),
      List.getElem?_eq_getElem (l:=U) (by omega),List.getElem?_eq_getElem (l:=V) (by omega)] at hLast
    exact fun h => hLast (congrArg some h)
  obtain ⟨l',r',hWsplit,hShift⟩ := recover_destination_band he hne hd hPad hw.nonempty
    hU hV hFirst' hLast' hX hY hW
  let L' := P*encode a b xi l'
  let R' := encode a b xi r'*Q
  have hTarget : L'*encode a b xi U*R'=q*x*t := by
    rw [hWsplit] at hW
    simpa only [L',R',encode_append,mul_assoc] using hW
  have hp := common_prefix_stops he hne (show 0<U.length by omega) (show 0<V.length by omega)
    hFirst' hX hY
  have hs := common_suffix_stops he hne (show 0<U.length by omega) (show 0<V.length by omega)
    hLast' hX hY
  have hlen := congrArg FreeMonoid.length hX
  simp only [length_mul,encode_length he] at hlen
  let k := width a xi
  change L.length+U.length*k+R.length=p.length+x.length+z.length at hlen
  have h3 : 3*k  ≤  U.length*k := Nat.mul_le_mul_right _ hU
  have hb : (2*xi.length+12+5)*a.length  ≤  k := by simp only [k,width,Nat.add_mul]; omega
  have h3d : 3*a.length  ≤  k := by simp only [k,width,Nat.add_mul]; omega
  refine ⟨l'++V++r',(hRepl l' r').mp (hWsplit ▸ hw),?_⟩
  have h := transport_word_splice hX hY hTarget hShift (by omega) (by omega)
  simpa only [L',R',encode_append,mul_assoc] using h

theorem padded_substitutable {a b xi P Q : Word A} (he : a.length=b.length) (hne : a≠b)
    (hd : 0<a.length) (hPad : P.length+Q.length<xi.length*a.length) (n : ℕ)
    {x y : Word A}
    (h : ∃ l r : Word A,
      (∃ v, SrcWord n v ∧ P*encode a b xi v*Q=l*x*r) ∧
      (∃ v, SrcWord n v ∧ P*encode a b xi v*Q=l*y*r)) :
    WordDist {w | ∃ v, SrcWord n v ∧ P*encode a b xi v*Q=w} x y := by
  obtain ⟨l,r,⟨u,hu,hx⟩,⟨v,hv,hy⟩⟩ := h
  intro p q
  constructor
  · rintro ⟨w,hw,hW⟩
    exact padded_literal_replacement he hne hd hPad hu hv hw hx hy hW
  · rintro ⟨w,hw,hW⟩
    exact padded_literal_replacement he hne hd hPad hv hu hw hy hx hW

theorem TestCode.subOne_target {S U : Type*} [Semigroup S] [Semigroup U]
    {t : PosWord A →ₙ* S} {C : P13.Observation.Tests S} (c : TestCode t C)
    (s : PosWord A →ₙ* U) (n : ℕ) : SubOne (c.target n) s := by
  intro x y _ h
  exact padded_substitutable c.length_eq c.distinct c.base_pos c.pad_bound n h

end P13.Lower
