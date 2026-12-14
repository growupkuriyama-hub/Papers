import P13.AppendixSlidingFinite
import P13.AppendixIdealEntry
import Mathlib.Algebra.Group.WithOne.Basic

/-! No two distinct comparable idempotents in a positive sliding
image. The property descends to surjective images by lifting
idempotents with positive powers in the source. -/
namespace P13.AppendixSliding

open P11.FixedTyping
variable {A H : Type*} [Group H]
variable {k : ℕ} {ν : List A → H}

theorem suffix_append_of_le_right (k : ℕ) (u v : List A) (hv : k ≤ v.length) :
    suffix k (u++v)=suffix k v := by
  apply List.reverse_injective
  simp only [suffix_reverse,List.reverse_append]
  exact List.take_append_of_le_length (by simpa using hv)

theorem long_append_window {u v : List A} (hu : 2*k ≤ u.length) (hv : 2*k ≤ v.length) :
    windowCode k (u++v)=.inr (u.take k,suffix k v) := by
  have hP : k ≤ u.length := by omega
  have hQ : k ≤ v.length := by omega
  have hA : 2*k ≤ (u++v).length := by rw [List.length_append]; omega
  simp only [windowCode,isLong,hA,decide_true,if_true,List.take_append_of_le_length hP,suffix_append_of_le_right k u v hQ]

namespace Image

theorem sig_product_val {b} (c d : Image b k ν) :
    (c*d).val=signature k ν (c.rep++d.rep) := rfl

theorem idempotent_long (c : Image true k ν) (hc : c*c=c) : 2*k ≤ c.rep.length := by
  by_contra hl
  have hw : windowCode k c.rep=windowCode k (c.rep++c.rep) := by
    simpa only [sig_product_val,←c.rep_spec,signature] using congrArg (fun x : Image true k ν => x.val.1) hc.symm
  have he := short_congr hw (by omega)
  have hh := congrArg List.length he
  rw [List.length_append] at hh
  exact c.rep_positive rfl (List.length_eq_zero_iff.mp (by omega))

theorem comparable_false (c d : Image true k ν) (hc : c*c=c) (hD : ProperBelow c d) : False := by
  have hl := idempotent_long c hc
  have hr := idempotent_long d hD.1
  have codes (x y z : Image true k ν) (h : x*y=z) :
      windowCode k (x.rep++y.rep)=windowCode k z.rep := by
    simpa only [sig_product_val,←z.rep_spec,signature] using congrArg (fun c : Image true k ν => c.val.1) h
  have hp : c.rep.take k=d.rep.take k := by
    have hh := codes c d d hD.2.2.1
    rw [long_append_window hl hr] at hh
    exact (congrArg (prefixCode k) hh).trans (prefixCode_word k d.rep)
  have hq : suffix k c.rep=suffix k d.rep := by
    have hh := codes d c d hD.2.2.2
    rw [long_append_window hr hl] at hh
    exact (congrArg (suffixCode k) hh).trans (suffixCode_word k d.rep)
  have group_idem (x : Image true k ν) (hx : x*x=x) (hL : 2*k ≤ x.rep.length) :
      gamma k ν x.rep * delta k ν (suffix k x.rep) (x.rep.take k) * gamma k ν x.rep =
        gamma k ν x.rep := by
    have hh := congrArg (fun c : Image true k ν => c.val.2) hx
    change (x*x).val.2=x.val.2 at hh
    rw [sig_product_val,←x.rep_spec] at hh
    change gamma k ν (x.rep++x.rep)=gamma k ν x.rep at hh
    simpa only [gamma_long_append hL hL] using hh
  have heC := group_idem c hc hl
  have heD := group_idem d hD.1 hr
  rw [hp,hq] at heC
  let Δ := delta k ν (suffix k d.rep) (d.rep.take k)
  have hg (g : H) (he : g*Δ*g=g) : Δ*g=1 := by
    apply mul_left_cancel (a:=g)
    rwa [mul_one,←mul_assoc]
  have hgEq : gamma k ν c.rep=gamma k ν d.rep :=
    mul_left_cancel (a:=Δ) ((hg _ heC).trans (hg _ heD).symm)
  apply hD.2.1
  apply Subtype.ext
  rw [←d.rep_spec,←c.rep_spec]
  simp [signature,windowCode,isLong,hl,hr,hp,hq,hgEq]

end Image

section Lift

variable {M N : Type*} [Semigroup M] [Semigroup N]

theorem idem_pow {x : WithOne M} (h : x*x=x) {n : ℕ} (hn : 0 < n) : x^n=x := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction q with
  | zero => exact pow_one _
  | succ q ih => rw [pow_succ,ih (Nat.succ_pos q),h]

theorem lift_idempotent [Finite M] (f : M →ₙ* N) {x : M} {e : N}
    (he : e*e=e) (hx : f x=e) :
    ∃ a : M, a*a=a ∧ f a=e ∧ ∃ n>0,(x : WithOne M)^n=(a : WithOne M) := by
  letI : Fintype M := Fintype.ofFinite M
  letI : Fintype (WithOne M) := inferInstanceAs (Fintype (Option M))
  obtain ⟨n,hn,hIdem⟩ := exists_pos_idempotent_pow (x : WithOne M)
  obtain ⟨a,ha⟩ := P13.AppendixIdeal.pow_positive_coe x hn
  rw [ha,←WithOne.coe_mul] at hIdem
  have hA := congrArg (WithOne.map f) ha
  simp only [map_pow,WithOne.map_coe,hx,
    idem_pow (show (e : WithOne N)*e=e by rw [←WithOne.coe_mul,he]) hn] at hA
  exact ⟨a,Option.some.inj hIdem,(Option.some.inj hA).symm,n,hn,ha⟩

theorem no_pair_surjective [Finite M] (f : M →ₙ* N) (hf : Function.Surjective f)
    (hNo : ∀ a b : M,a*a=a → ProperBelow a b → False) :
    ∀ e d : N,e*e=e → ProperBelow e d → False := by
  intro e d he hd
  obtain ⟨x,hx⟩ := hf e
  obtain ⟨a,ha,ha',_⟩ := lift_idempotent f he hx
  obtain ⟨z,hz⟩ := hf d
  have hmid : f (a*z*a)=d := by simp only [map_mul,ha',hz,hd.2.2.1,hd.2.2.2]
  obtain ⟨b,hb,hb',n,hn,hpow⟩ := lift_idempotent f hd.1 hmid
  apply hNo a b ha
  have habsorbs (m : ℕ) (hm : 0 < m) :
      (a : WithOne M)*((a*z*a : M) : WithOne M)^m=((a*z*a : M) : WithOne M)^m ∧
        ((a*z*a : M) : WithOne M)^m*(a : WithOne M)=((a*z*a : M) : WithOne M)^m := by
    have hl : a*(a*z*a)=a*z*a := by simp only [←mul_assoc,ha]
    have hr : (a*z*a)*a=a*z*a := by rw [mul_assoc (a*z),ha]
    have hL : (a : WithOne M)*((a*z*a : M) : WithOne M)=((a*z*a : M) : WithOne M) := by rw [←WithOne.coe_mul,hl]
    have hR : ((a*z*a : M) : WithOne M)*(a : WithOne M)=((a*z*a : M) : WithOne M) := by rw [←WithOne.coe_mul,hr]
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact ⟨by rw [pow_succ',←mul_assoc,hL],by rw [pow_succ,mul_assoc,hR]⟩
  obtain ⟨hl,hr⟩ := habsorbs n hn
  rw [hpow,←WithOne.coe_mul] at hl hr
  exact ⟨hb,fun h => hd.2.1 (by rw [←hb',h,ha']),Option.some.inj hl,Option.some.inj hr⟩

end Lift
end P13.AppendixSliding
