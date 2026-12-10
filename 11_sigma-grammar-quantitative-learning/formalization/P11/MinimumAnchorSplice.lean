import P11.MinimalCorner
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum

/-! An intrinsic proof of the alternating-anchor splice in Proposition 7.4.
Use two finite prefix values instead of a Rees matrix and group ratios.
This costs a larger observer-only constant but needs no coordinate theorem. -/

namespace P11.FixedTyping

/-- The finite stability step, stated with its actual two-sided factorization. -/
theorem finite_left_stable {M : Type*} [Monoid M] [Finite M]
    {a x u v : M} (h : a=u*(x*a)*v) : ∃ z, z*(x*a)=a := by
  let b := u*x
  have hb : a=b*a*v := by simpa only [b,mul_assoc] using h
  obtain ⟨n,hn,hi⟩ := exists_pos_idempotent_pow v
  have iterate (k : ℕ) : a=b^k*a*v^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        a = b*a*v := hb
        _ = b*(b^k*a*v^k)*v := congrArg (fun t => b*t*v) ih
        _ = b^(k+1)*a*v^(k+1) := by
          rw [pow_succ' b,pow_succ v]
          simp only [mul_assoc]
  have hv : a*v^n=a := by
    calc
      a*v^n = (b^n*a*v^n)*v^n := congrArg (· * v^n) (iterate n)
      _ = b^n*a*v^n := by rw [mul_assoc,hi]
      _ = a := (iterate n).symm
  have he : b^n*a=a := by simpa only [mul_assoc,hv] using (iterate n).symm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨b^k*u,by simpa only [pow_succ,b,mul_assoc] using he⟩

namespace MinimalIdeal

variable {S : Type*} [Semigroup S] [Finite S] (K : MinimalIdeal S)

/-- If two prefixes end at the same minimal-ideal anchor, either
is a left multiple of the other, including nonidempotent anchors. -/
theorem common_right_anchor {a : S} (ha : a ∈ K.carrier) (x y : WithOne S) :
    ∃ z : WithOne S, z*(x*(a : WithOne S))=y*(a : WithOne S) := by
  have hex : ∃ t : S, (t : WithOne S)=x*(a : WithOne S) := by
    induction x using WithOne.recOneCoe with
    | one => exact ⟨a,(one_mul _).symm⟩
    | coe t => exact ⟨t*a,WithOne.coe_mul ..⟩
  obtain ⟨t,ht⟩ := hex
  obtain ⟨u,v,huv⟩ := K.mem_principal t ha
  rw [ht] at huv
  letI : Fintype S := Fintype.ofFinite S
  letI : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
  obtain ⟨z,hz⟩ := finite_left_stable huv
  exact ⟨y*z,by rw [mul_assoc,hz]⟩

end MinimalIdeal

namespace MinimumAnchorSplice

variable {S : Type*} [Semigroup S]

structure Step (S : Type*) where
  oldGap : WithOne S
  newGap : WithOne S
  anchor : S

def Step.value (p : Step S) (new : Bool) : WithOne S :=
  (if new then p.newGap else p.oldGap)*(p.anchor : WithOne S)

def values (xs : List (Step S)) (new : Bool) : List (WithOne S) :=
  xs.map (·.value new)

def anchored (a : S) (xs : List (Step S)) (new : Bool) : WithOne S :=
  (a : WithOne S)*(values xs new).prod

theorem values_append (x y : List (Step S)) (b : Bool) :
    values (x++y) b = values x b ++ values y b := by simp [values]

theorem anchored_append (a : S) (x y : List (Step S)) (b : Bool) :
    anchored a (x++y) b=anchored a x b*(values y b).prod := by
  simp [anchored,values_append,mul_assoc]

/-- Both evaluations through the same last fixed anchor belong to one
principal-left-ideal class. -/
theorem anchored_left_multiple [Finite S] (K : MinimalIdeal S) {a : S}
    (xs : List (Step S)) (hs : ∀ p ∈ xs, p.anchor ∈ K.carrier) :
    ∃ z : WithOne S, z*anchored a xs true=anchored a xs false := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨1,by simp [anchored,values]⟩
  | append_singleton xs p ih =>
    simp only [anchored_append]
    have hK := hs p (List.mem_append_right _ (by simp))
    have he (b : Bool) : (values [p] b).prod=p.value b := by simp [values]
    simp only [he,Step.value,Bool.true_eq,if_true,Bool.false_eq_true,if_false,← mul_assoc]
    simpa only [mul_assoc] using K.common_right_anchor hK
      (anchored a xs true*p.newGap) (anchored a xs false*p.oldGap)

theorem anchored_mem (K : MinimalIdeal S) {a : S} (ha : a ∈ K.carrier)
    (xs : List (Step S)) (b : Bool) :
    ∃ k : K.carrier, (k.val : WithOne S)=anchored a xs b := by
  let m := (values xs b).prod
  change ∃ k : K.carrier, (k.val : WithOne S)=(a : WithOne S)*m
  induction m using WithOne.recOneCoe with
  | one => exact ⟨⟨a,ha⟩,by simp⟩
  | coe x => exact ⟨⟨a*x,K.mul_mem_right ha⟩,WithOne.coe_mul ..⟩

/-- Choose a nonempty interval of replacement gaps. The rest of the
word, including every anchor, remains literally unchanged. -/
theorem exists_neutral_interval [Finite S] (K : MinimalIdeal S) {a : S}
    (ha : a ∈ K.carrier) (xs : List (Step S)) (hs : ∀ p ∈ xs, p.anchor ∈ K.carrier)
    (hn : (Nat.card K.carrier)^2 ≤ xs.length) :
    ∃ pre mid post : List (Step S), xs=pre++mid++post ∧ mid≠[] ∧
      anchored a pre false*(values mid true).prod*(values post false).prod =
        anchored a xs false := by
  classical
  letI := Fintype.ofFinite K.carrier
  let val (k : ℕ) (b : Bool) := Classical.choose (anchored_mem K ha (xs.take k) b)
  have hval (k : ℕ) (b : Bool) : ((val k b).val : WithOne S)=anchored a (xs.take k) b :=
    Classical.choose_spec (anchored_mem K ha (xs.take k) b)
  let f : Fin (xs.length+1) → K.carrier × K.carrier := fun k => (val k.val false,val k.val true)
  have hn' : Fintype.card (K.carrier × K.carrier)≤xs.length := by
    simpa [Fintype.card_prod,pow_two,Nat.card_eq_fintype_card] using hn
  have hf : ¬Function.Injective f := by
    intro hinj
    have hc := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin] at hc
    omega
  have hrepeat : ∃ i j, i < j ∧ j ≤ xs.length ∧
      anchored a (xs.take i) false=anchored a (xs.take j) false ∧
      anchored a (xs.take i) true=anchored a (xs.take j) true := by
    simp only [Function.Injective,not_forall] at hf
    obtain ⟨i,j,he,hne⟩ := hf
    have hlt : i.val < j.val ∨ j.val < i.val := by
      by_contra h
      exact hne (Fin.ext (by omega))
    have hi := i.isLt
    have hj := j.isLt
    have hsame (b : Bool) : anchored a (xs.take i.val) b = anchored a (xs.take j.val) b := by
      rw [← hval,← hval]
      cases b with
      | false => exact congrArg (fun p : K.carrier × K.carrier => (p.1.val : WithOne S)) he
      | true => exact congrArg (fun p : K.carrier × K.carrier => (p.2.val : WithOne S)) he
    rcases hlt with hij | hji
    · exact ⟨i.val,j.val,hij,by omega,hsame false,hsame true⟩
    · exact ⟨j.val,i.val,hji,by omega,(hsame false).symm,(hsame true).symm⟩
  obtain ⟨i,j,hij,hj,ho,hnew⟩ := hrepeat
  let pre := xs.take i
  let mid := (xs.take j).drop i
  let post := xs.drop j
  have hp : pre++mid=xs.take j := by
    simpa only [pre,mid,List.take_take,Nat.min_eq_left hij.le] using
      List.take_append_drop i (xs.take j)
  have hall : xs=pre++mid++post := by rw [hp,List.take_append_drop]
  have hm : mid≠[] := by
    intro h
    have he := congrArg List.length h
    simp only [mid,List.length_drop,List.length_take,List.length_nil,min_eq_left hj] at he
    omega
  obtain ⟨z,hz⟩ := anchored_left_multiple K pre (fun p hp => hs p (List.mem_of_mem_take hp))
  change anchored a pre false=anchored a (xs.take j) false at ho
  change anchored a pre true=anchored a (xs.take j) true at hnew
  rw [← hp,anchored_append] at ho hnew
  refine ⟨pre,mid,post,hall,hm,?_⟩
  have hfix : anchored a pre false*(values mid true).prod=anchored a pre false := by
    rw [← hz,mul_assoc,← hnew]
  rw [hfix,ho]
  calc
    _ = anchored a (pre++mid++post) false := by simp [anchored_append,values_append,mul_assoc]
    _ = _ := congrArg (fun xs => anchored a xs false) hall.symm

end MinimumAnchorSplice
end P11.FixedTyping
