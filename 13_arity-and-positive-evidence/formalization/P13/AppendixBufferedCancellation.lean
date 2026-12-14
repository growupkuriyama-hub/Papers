import P13.AppendixLocalGroup

/-! The two long gaps in Appendix A.3 are sufficient for cancellation.
Rees multiplication gives fixed common row and column; left and right
ambient actions multiply the group coordinate by fixed group elements. -/
namespace P13.AppendixRees

open P11.FixedTyping
variable {S I H J : Type*} [Semigroup S] [Group H]
variable {K : MinimalIdeal S} (R : Coordinates K I H J)

theorem fixed_cell_cancel (i₀ i : I) (j₀ j : J) (a b : S) (x y : H)
    (he : a*R.val (i,x,j)*b=a*R.val (i,y,j)*b) : x=y := by
  rw [R.left_multiply j₀ j i x a,R.left_multiply j₀ j i y a,
    R.right_multiply i₀ _ _ j b,R.right_multiply i₀ _ _ j b] at he
  have h := congrArg (fun p : I × H × J => p.2.1)
    (R.pack.injective (Subtype.ext he))
  exact mul_left_cancel (mul_right_cancel h)

theorem gap_cell (i₀ i i' : I) (j j' : J) (g d : H) (m : WithOne S) :
    ∃ x : H, (R.val (i,g,j) : WithOne S)*m*(R.val (i',d,j') : WithOne S)
      = (R.val (i,x,j') : WithOne S) := by
  induction m using WithOne.recOneCoe with
  | one =>
    refine ⟨g*R.P j i'*d,?_⟩
    rw [mul_one,←WithOne.coe_mul,R.multiplication]
  | coe y =>
    let p := R.rightAction i₀ j y
    refine ⟨g*p.1*R.P p.2 i'*d,?_⟩
    rw [←WithOne.coe_mul,←WithOne.coe_mul,R.right_multiply i₀ i g j y,R.multiplication]

include R in
theorem cap_gap_cancel (i₀ : I) (j₀ : J) {G D : S} (hG : G ∈ K.carrier)
    (hD : D ∈ K.carrier) (e : S) (p m m' : WithOne S)
    (h : (e : WithOne S)*p*((G : WithOne S)*m*(D : WithOne S))*(e : WithOne S) =
      (e : WithOne S)*p*((G : WithOne S)*m'*(D : WithOne S))*(e : WithOne S)) :
    (G : WithOne S)*m*(D : WithOne S)=(G : WithOne S)*m'*(D : WithOne S) := by
  let u := R.pack.symm ⟨G,hG⟩
  let v := R.pack.symm ⟨D,hD⟩
  have hu : R.val (u.1,u.2.1,u.2.2)=G := by
    rw [Prod.mk.eta]
    exact R.val_coord G hG
  have hv : R.val (v.1,v.2.1,v.2.2)=D := by
    rw [Prod.mk.eta]
    exact R.val_coord D hD
  obtain ⟨x,hx⟩ := gap_cell R i₀ u.1 v.1 u.2.2 v.2.2 u.2.1 v.2.1 m
  obtain ⟨y,hy⟩ := gap_cell R i₀ u.1 v.1 u.2.2 v.2.2 u.2.1 v.2.1 m'
  rw [hu,hv] at hx hy
  rw [hx,hy] at h ⊢
  have hA : ∃ a : S,(e : WithOne S)*p=(a : WithOne S) := by
    induction p using WithOne.recOneCoe with
    | one => exact ⟨e,mul_one _⟩
    | coe x => exact ⟨e*x,(WithOne.coe_mul e x).symm⟩
  obtain ⟨a,ha⟩ := hA
  rw [ha,←WithOne.coe_mul,←WithOne.coe_mul,←WithOne.coe_mul,←WithOne.coe_mul] at h
  have he := fixed_cell_cancel R i₀ u.1 j₀ v.2.2 a e x y (Option.some.inj h)
  rw [he]

end P13.AppendixRees
