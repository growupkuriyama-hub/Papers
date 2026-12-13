import P13.LowerFiveCode

/-! Either complete visible tag suffices, even when the cut is
inside the marker or in a different part of the payload. -/
namespace P13.Lower
open P11.FixedTyping.LowerCodeWords P11.FixedTyping.LowerEncodedMarkers
open FreeMonoid

variable {A : Type*}

private theorem local_prefix (u v : Word A) : u.toList <+: (u*v).toList :=
  ⟨v.toList,rfl⟩

private theorem same_length_prefix {u v w : Word A}
    (hu : u.toList <+: w.toList) (hv : v.toList <+: w.toList)
    (h : u.length=v.length) : u=v := by
  apply FreeMonoid.toList.injective
  rcases List.prefix_or_prefix_of_prefix hu hv with h'|h'
  · exact h'.eq_of_length h
  · exact (h'.eq_of_length h.symm).symm

private theorem blocks_injective {B : Type*} (f : B→Word A)
    (hf : Function.Injective f) (d : ℕ) (hd : 0<d) (hlen : ∀ x, (f x).length=d) :
    Function.Injective (fun xs : List B => (xs.map f).prod) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y t =>
      have he := congrArg FreeMonoid.length h
      simp only [List.map_nil,List.prod_nil,List.map_cons,List.prod_cons,FreeMonoid.length_one,
        FreeMonoid.length_mul,hlen] at he
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have he := congrArg FreeMonoid.length h
      simp only [List.map_nil,List.prod_nil,List.map_cons,List.prod_cons,FreeMonoid.length_one,
        FreeMonoid.length_mul,hlen] at he
      omega
    | cons y ys =>
      change f x*(xs.map f).prod=f y*(ys.map f).prod at h
      have hx := local_prefix (f x) (xs.map f).prod
      have hy := local_prefix (f y) (ys.map f).prod
      have hxy : x=y := hf (same_length_prefix hx (h.symm ▸ hy) ((hlen x).trans (hlen y).symm))
      subst y
      exact congrArg (x::·) (ih (mul_left_cancel h))

private def tagBits : Source→List Bool
  | .leaf => [false,false,false]
  | .full => [false,false,true]
  | .closeFull => [false,true,false]
  | .reduced => [false,true,true]
  | .closeReduced => [true,false,false]

theorem tag_injective {a b : Word A} (h : a.length=b.length) (hne : a≠b) :
    Function.Injective (tag a b) := by
  have hd : 0<a.length := by
    by_contra! bad
    have ha := FreeMonoid.length_eq_zero.mp (Nat.eq_zero_of_le_zero bad)
    have hb := FreeMonoid.length_eq_zero.mp (h.symm.trans (Nat.eq_zero_of_le_zero bad))
    exact hne (ha.trans hb.symm)
  let f (z : Bool) := if z then b else a
  have hc : Function.Injective f := by
    intro x y he
    cases x <;> cases y <;> simp_all [f]
  have hlen : ∀ z, (f z).length=a.length := by
    intro z
    cases z <;> simp [f,←h]
  have hbits (x : Source) : tag a b x=((tagBits x).map f).prod := by
    cases x <;> simp [tag,tagBits,f,mul_assoc]
  intro x y he
  rw [hbits,hbits] at he
  have hh := blocks_injective f hc a.length hd hlen he
  cases x <;> cases y <;> simp_all [tagBits]

theorem visible_tag {a b xi : Word A} (he : a.length=b.length) (hne : a≠b)
    {x y : Source} {q : ℕ}
    (h : q=(2*xi.length+12+2)*a.length ∨ q=(2*xi.length+12+5+xi.length)*a.length)
    (seen : ∀ i<3*a.length, (code a b xi x).toList[q+i]?=(code a b xi y).toList[q+i]?) :
    x=y := by
  let r := 2*xi.length+12
  let m := marker a b r
  have hTag (z : Source) (i : ℕ) (hi : i<3*a.length) :
      (code a b xi z).toList[q+i]?=(tag a b z).toList[i]? := by
    have hi' : i<(tag a b z).length := (tag_length he z).symm ▸ hi
    rcases h with hq | hq
    · have hm : m.length=q := (marker_length he r).trans hq.symm
      have hL := segment_lookup m (tag a b z) (payload a xi z*tag a b z) hi'
      rw [hm] at hL
      simpa only [code,m,mul_assoc] using hL
    · let p := m*tag a b z*payload a xi z
      have hp : p.length=q := by
        rw [hq]
        simp only [p,FreeMonoid.length_mul,tag_length he z,marker_length he r,payload_length,
          r,m,Nat.add_mul]
        omega
      have hL := segment_lookup p (tag a b z) 1 hi'
      rw [hp,mul_one] at hL
      exact hL
  apply tag_injective he hne
  apply FreeMonoid.toList.injective
  apply List.ext_getElem?
  intro i
  by_cases hi : i<3*a.length
  · exact (hTag x i hi).symm.trans ((seen i hi).trans (hTag y i hi))
  · have hx : (tag a b x).toList.length ≤ i := by change (tag a b x).length ≤ i; rw [tag_length he]; omega
    have hy : (tag a b y).toList.length ≤ i := by change (tag a b y).length ≤ i; rw [tag_length he]; omega
    rw [List.getElem?_eq_none hx,List.getElem?_eq_none hy]

end P13.Lower
