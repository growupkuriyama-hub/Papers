import P13.OutsidePowerBases
import P13.IdempotentBase
import P13.BoundedRegular
import P13.GreedyCutSpelling

/-! Literal outside-ideal bounded spelling and its version with
jointly idempotent bases for a single completion slot. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.LocalPeriod P13.Observation

variable {A S T : Type*} [Semigroup S] [Fintype S] [Semigroup T] [Fintype T]

theorem outside_bounded_shape (t : PosWord A →ₙ* T) (onto : Function.Surjective t)
    (C : Tests T) (hFC : RestrictedFibreCondition C t) :
    ∃ c : ℕ, ∀ w : PosWord A, t w∉safeIdeal C → BoundedShape c 3 w.val := by
  classical
  obtain ⟨B,hB⟩ := finite_outside_bases t onto C hFC
  let c := B.sup FreeMonoid.length
  refine ⟨2*c,?_⟩
  intro w hw
  obtain ⟨a,ha,haNE,N,l,r,hPow⟩ := hB w hw
  have hb := Finset.le_sup (f:=FreeMonoid.length) ha
  have haLen : 0<a.length := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr haNE)
  have hSpell : powerWord a.toList N=l.toList++w.val.toList++r.toList := by
    have hP : FreeMonoid.ofList (powerWord a.toList N)=a^N := by
      rw [powerWord_ofList,FreeMonoid.ofList_toList]
    simpa only [FreeMonoid.toList_ofList,FreeMonoid.toList_mul] using
      congrArg FreeMonoid.toList (hP.trans hPow)
  obtain ⟨u,v,k,hs,hShort,_⟩ := factor_of_power haLen hSpell
  refine ⟨[(FreeMonoid.ofList u,1),(a,k),(FreeMonoid.ofList v,1)],le_rfl,?_,?_⟩
  · intro b hb'
    change u.length+v.length≤2*a.length at hShort
    have hu : u.length≤2*c := by change a.length≤c at hb; omega
    have hv : v.length≤2*c := by change a.length≤c at hb; omega
    have hx : a.length≤2*c := by change a.length≤c at hb; omega
    rcases List.mem_cons.mp hb' with h | h
    · rw [h]; exact hu
    · rcases List.mem_cons.mp h with hh | hh
      · rw [hh]; exact hx
      · rw [List.mem_singleton.mp hh]; exact hv
  · have hs := congrArg FreeMonoid.ofList hs
    simpa only [Scan.product,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,pow_one,mul_one,
      mul_assoc,FreeMonoid.ofList_append,FreeMonoid.ofList_toList,powerWord_ofList] using hs.symm

theorem outside_bounded_regular [Finite A] (t : PosWord A →ₙ* T) (onto : Function.Surjective t)
    (C : Tests T) (hFC : RestrictedFibreCondition C t) :
    ∃ c : ℕ, ∃ E : RegularExpression A,
      (∀ w : Word A, w.toList ∈ E.matches' ↔ BoundedShape c 3 w) ∧
      ∀ w : PosWord A, t w∉safeIdeal C → w.val.toList ∈ E.matches' := by
  obtain ⟨c,hc⟩ := outside_bounded_shape t onto C hFC
  obtain ⟨E,hE⟩ := bounded_shape_is_regular (A:=A) c 3
  exact ⟨c,E,hE,fun w hw => (hE w.val).mpr (hc w hw)⟩

theorem outside_joint_idempotent_bases
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (onto : Function.Surjective t)
    (C : Tests T) (hFC : RestrictedFibreCondition C t) :
    ∃ B : Finset (FreeMonoid A), ∃ D : ℕ, ∀ w : PosWord A, t w∉safeIdeal C →
      ∃ (b : PosWord A) (k : ℕ) (u v : FreeMonoid A),
        b.val∈B ∧ s b*s b=s b ∧ t b*t b=t b ∧
        w.val=u*b.val^k*v ∧ u.length+v.length≤D := by
  classical
  obtain ⟨B,hB⟩ := finite_outside_bases t onto C hFC
  let m := (Fintype.card (S×T)).factorial
  let D := (m+1)*B.sup FreeMonoid.length
  refine ⟨B.image (·^m),D,?_⟩
  intro w hW
  obtain ⟨a,ha,haNE,N,l,r,hPow⟩ := hB w hW
  let a' : PosWord A := ⟨a,haNE⟩
  obtain ⟨b,k,u,v,hb,hTy,hShape,hLength⟩ := idempotent_factor (joint s t) a' w N l r hPow
  exact ⟨b,k,u,v,Finset.mem_image.mpr ⟨a,ha,hb.symm⟩,
    congrArg Prod.fst hTy,congrArg Prod.snd hTy,hShape,
    hLength.trans (Nat.mul_le_mul_left _ (Finset.le_sup (f:=FreeMonoid.length) ha))⟩

end P13.OneHole
