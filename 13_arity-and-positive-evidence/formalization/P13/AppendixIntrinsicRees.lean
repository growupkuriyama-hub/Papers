import P13.AppendixReesAction
import P13.AppendixIdealEntry

/-! Rees coordinates for the minimal ideal, constructed intrinsically
from one idempotent corner. A normalized row is fixed on the right
by e and is sent to e on the left, with the dual conditions for columns. -/
namespace P13.AppendixRees.Intrinsic
open P11.FixedTyping
variable {S : Type*} [Semigroup S] [Finite S]
variable (K : MinimalIdeal S) (e : S) (he : e*e=e) (heK : e ∈ K.carrier)

noncomputable def cornerGroup : Group (Corner e) :=
  letI := Corner.monoid e he
  groupOfIsUnit (K.isUnit_corner he heK)

def Row := {x : S // x ∈ K.carrier ∧ x*e=x ∧ e*x=e}
def Col := {x : S // x ∈ K.carrier ∧ e*x=x ∧ x*e=e}

def rowBase : Row K e := ⟨e,heK,he,he⟩
def colBase : Col K e := ⟨e,heK,he,he⟩

variable {K e heK he}


-- The instances are made explicit in definitions using only the corner carrier.
noncomputable def row (x : S) : Row K e :=
  letI := cornerGroup K e he heK
  let g := Corner.sandwich he x
  ⟨x*e*(g⁻¹).val,K.mul_mem_right (K.mul_mem_left heK),by
    rw [mul_assoc,(g⁻¹).property.2],
    by
      rw [←mul_assoc,←mul_assoc]
      change g.val*(g⁻¹).val=e
      exact congrArg Subtype.val (mul_inv_cancel g)⟩

noncomputable def col (x : S) : Col K e :=
  letI := cornerGroup K e he heK
  let g := Corner.sandwich he x
  ⟨(g⁻¹).val*(e*x),K.mul_mem_left (K.mul_mem_right heK),by
    rw [←mul_assoc,(g⁻¹).property.1],
    by
      rw [mul_assoc]
      change (g⁻¹).val*g.val=e
      exact congrArg Subtype.val (inv_mul_cancel g)⟩

def packed (p : Row K e × Corner e × Col K e) : {x : S // x∈K.carrier} :=
  ⟨p.1.val*p.2.1.val*p.2.2.val,K.mul_mem_right (K.mul_mem_right p.1.property.1)⟩

noncomputable def unpacked (x : {x : S // x∈K.carrier}) : Row K e × Corner e × Col K e :=
  (row (he:=he) (heK:=heK) x.val,Corner.sandwich he x.val,col (he:=he) (heK:=heK) x.val)

private theorem val_cmul (x y : Corner e) :
    letI := cornerGroup K e he heK
    (x*y).val=x.val*y.val := rfl

private theorem val_cone : letI := cornerGroup K e he heK; (1 : Corner e).val=e := rfl

omit [Finite S] in
theorem sandwich_packed (l : Row K e) (g : Corner e) (r : Col K e) :
    Corner.sandwich he (packed (l,g,r)).val=g := by
  apply Subtype.ext
  change e*(l.val*g.val*r.val)*e=g.val
  rw [←mul_assoc e (l.val*g.val) r.val,←mul_assoc e l.val g.val,l.property.2.2,
    g.property.1,mul_assoc,r.property.2.2,g.property.2]

theorem unpack_packed (p : Row K e × Corner e × Col K e) :
    unpacked (he:=he) (heK:=heK) (packed p)=p := by
  letI := cornerGroup K e he heK
  rcases p with ⟨l,g,r⟩
  have hg := sandwich_packed (he:=he) l g r
  refine Prod.ext (Subtype.ext ?_) (Prod.ext hg (Subtype.ext ?_))
  · change (l.val*g.val*r.val)*e*((Corner.sandwich he (packed (l,g,r)).val)⁻¹).val=l.val
    rw [hg,mul_assoc (l.val*g.val) r.val e,r.property.2.2,mul_assoc l.val g.val e,g.property.2,
      mul_assoc (l.val) g.val,←val_cmul (he:=he) (heK:=heK), mul_inv_cancel, val_cone (he:=he) (heK:=heK),l.property.2.1]
  · change ((Corner.sandwich he (packed (l,g,r)).val)⁻¹).val*(e*(l.val*g.val*r.val))=r.val
    rw [hg,←mul_assoc e (l.val*g.val) r.val,←mul_assoc e l.val g.val,l.property.2.2,
      g.property.1,←mul_assoc,←val_cmul (he:=he) (heK:=heK),inv_mul_cancel,val_cone (he:=he) (heK:=heK),r.property.2.1]

private theorem corner_mul_coe (x y : Corner e) :
    letI := cornerGroup K e he heK
    ((x*y).val : WithOne S)=(x.val : WithOne S)*(y.val : WithOne S) :=
  WithOne.coe_mul x.val y.val

theorem primitive_reconstruction (x : {x : S // x∈K.carrier}) :
    letI := cornerGroup K e he heK
    x.val*e*((Corner.sandwich he x.val)⁻¹).val*(e*x.val)=x.val := by
  letI := cornerGroup K e he heK
  let g := Corner.sandwich he x.val
  obtain ⟨a,b,hx⟩ := K.mem_principal e x.property
  let ca := Corner.cap he a
  let cb := Corner.cap he b
  have hca : (ca.val : WithOne S)=(e : WithOne S)*a*(e : WithOne S) := Corner.coe_cap he a
  have hcb : (cb.val : WithOne S)=(e : WithOne S)*b*(e : WithOne S) := Corner.coe_cap he b
  have he₁ : (e : WithOne S)*(e : WithOne S)=(e : WithOne S) := by rw [←WithOne.coe_mul,he]
  have hG : g=ca*cb := by
    apply Subtype.ext
    apply Option.some.inj
    change ((e*x.val*e : S) : WithOne S)=((ca*cb).val : WithOne S)
    rw [corner_mul_coe (he:=he) (heK:=heK),hca,hcb]
    have hcollapse (x : WithOne S) : (e : WithOne S)*((e : WithOne S)*x)=(e : WithOne S)*x := by
      rw [←mul_assoc,he₁]
    simp only [WithOne.coe_mul,hx,mul_assoc,hcollapse]
  have hr : (x.val : WithOne S)*(e : WithOne S)=a*(cb.val : WithOne S) := by
    rw [hx,hcb]
    simp only [mul_assoc]
  have hl : (e : WithOne S)*(x.val : WithOne S)=(ca.val : WithOne S)*b := by
    rw [hx,hca]
    simp only [mul_assoc]
  have hcancel : cb*g⁻¹*ca=1 := by
    rw [hG,mul_inv_rev,←mul_assoc cb,mul_inv_cancel,one_mul,inv_mul_cancel]
  apply Option.some.inj
  change ((x.val*e*(g⁻¹).val*(e*x.val) : S) : WithOne S)=(x.val : WithOne S)
  simp only [WithOne.coe_mul,hr,hl]
  calc
    a*(cb.val : WithOne S)*((g⁻¹).val : WithOne S)*((ca.val : WithOne S)*b) =
        a*((cb.val : WithOne S)*((g⁻¹).val : WithOne S)*(ca.val : WithOne S))*b := by
      simp only [mul_assoc]
    _ = a*(e : WithOne S)*b := by
      rw [←corner_mul_coe (he:=he) (heK:=heK),←corner_mul_coe (he:=he) (heK:=heK),
        hcancel,val_cone (he:=he) (heK:=heK)]
    _ = _ := hx.symm

theorem pack_unpacked (x : {x : S // x∈K.carrier}) :
    packed (unpacked (he:=he) (heK:=heK) x)=x := by
  letI := cornerGroup K e he heK
  let g := Corner.sandwich he x.val
  apply Subtype.ext
  change (x.val*e*(g⁻¹).val)*g.val*((g⁻¹).val*(e*x.val))=x.val
  calc
    _ = ((x.val*e*(g⁻¹).val)*(g.val*(g⁻¹).val))*(e*x.val) := by simp only [mul_assoc]
    _ = x.val*e*(g⁻¹).val*(e*x.val) := by
      rw [←val_cmul (he:=he) (heK:=heK),mul_inv_cancel,val_cone (he:=he) (heK:=heK),
        mul_assoc (x.val*e) (g⁻¹).val e,(g⁻¹).property.2]
    _ = _ := primitive_reconstruction (he:=he) (heK:=heK) x

noncomputable def packEquiv : Row K e × Corner e × Col K e ≃ {x : S // x ∈ K.carrier} :=
  ⟨packed,unpacked (he:=he) (heK:=heK),unpack_packed (he:=he) (heK:=heK),pack_unpacked (he:=he) (heK:=heK)⟩

def sandwichEntry (r : Col K e) (l : Row K e) : Corner e :=
  ⟨r.val*l.val,by rw [←mul_assoc,r.property.2.1],by rw [mul_assoc,l.property.2.1]⟩

noncomputable def rees :
    letI := cornerGroup K e he heK
    Coordinates K (Row K e) (Corner e) (Col K e) := by
  letI := cornerGroup K e he heK
  refine ⟨sandwichEntry,packEquiv (he:=he) (heK:=heK),?_⟩
  intro i g j i' g' j'
  change (i.val*g.val*j.val)*(i'.val*g'.val*j'.val) = i.val*(g*sandwichEntry j i'*g').val*j'.val
  simp only [val_cmul (he:=he) (heK:=heK),sandwichEntry,mul_assoc]


omit [Finite S] in
theorem maximal_corner_carrier {M : Type*} [Group M]
    (f : M →ₙ* S) (h : f 1=e) (x : M) : e*f x=f x ∧ f x*e=f x := by
  constructor
  · rw [←h,←map_mul,one_mul]
  · rw [←h,←map_mul,mul_one]

end P13.AppendixRees.Intrinsic
