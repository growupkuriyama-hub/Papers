import P11.TransientFibreCondition
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option

/-! A positive product of at least `|S|` factors lies in the minimal
ideal whenever all idempotents do, using repeated nonempty prefixes
outside the ideal. No semigroup decomposition is needed for this step. -/
namespace P13.AppendixIdeal

open P11.FixedTyping
variable {S : Type*} [Semigroup S]

def prod (w : List S) : WithOne S := (w.map fun (s : S) => (s : WithOne S)).prod

theorem prod_append (u v : List S) : prod (u++v) = prod u*prod v := by
  simp only [prod,List.map_append,List.prod_append]

theorem prod_nonempty {w : List S} (hw : w ≠ []) : ∃ x : S, prod w=(x : WithOne S) := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a u =>
    change ∃ x : S, (a : WithOne S)*prod u=(x : WithOne S)
    induction (prod u) using WithOne.recOneCoe with
    | one => exact ⟨a,mul_one _⟩
    | coe b => exact ⟨a*b,(WithOne.coe_mul a b).symm⟩

theorem mul_right_mem (K : MinimalIdeal S) {x : S} (hx : x ∈ K.carrier) (y : WithOne S) :
    (x : WithOne S)*y ∈ (fun x : S => (x : WithOne S)) '' K.carrier := by
  induction y using WithOne.recOneCoe with
  | one => exact ⟨x,hx,(mul_one _).symm⟩
  | coe y => exact ⟨x*y,K.mul_mem_right hx,WithOne.coe_mul x y⟩

theorem mul_left_mem (K : MinimalIdeal S) {x : S} (hx : x ∈ K.carrier) (y : WithOne S) :
    y*(x : WithOne S) ∈ (fun x : S => (x : WithOne S)) '' K.carrier := by
  induction y using WithOne.recOneCoe with
  | one => exact ⟨x,hx,(one_mul _).symm⟩
  | coe y => exact ⟨y*x,K.mul_mem_left hx,WithOne.coe_mul y x⟩

theorem pow_positive_coe (s : S) {n : ℕ} (hn : 0 < n) :
    ∃ x : S, (s : WithOne S)^n=(x : WithOne S) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ]
  induction ((s : WithOne S)^m) using WithOne.recOneCoe with
  | one => exact ⟨s,one_mul _⟩
  | coe x => exact ⟨x*s,(WithOne.coe_mul x s).symm⟩

theorem long_product_enters [Fintype S] (K : MinimalIdeal S)
    (hAll : ∀ s : S, s*s=s → s ∈ K.carrier)
    (w : List S) (hw : Fintype.card S ≤ w.length) :
    prod w ∈ (fun x : S => (x : WithOne S)) '' K.carrier := by
  classical
  letI : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
  by_contra ho
  have hprefix (i : Fin (Fintype.card S)) :
      ∃ x : S, prod (w.take (i.val+1))=(x : WithOne S) ∧ x ∉ K.carrier := by
    have hn : (w.take (i.val+1)).length=i.val+1 :=
      List.length_take_of_le (i.isLt.trans_le hw)
    have hne : w.take (i.val+1)≠[] := fun he => by rw [he,List.length_nil] at hn; omega
    obtain ⟨x,hx⟩ := prod_nonempty hne
    refine ⟨x,hx,fun hK => ho ?_⟩
    rw [← List.take_append_drop (i.val+1) w,prod_append,hx]
    exact mul_right_mem K hK _
  let f : Fin (Fintype.card S) → {x : S // x ∉ K.carrier} :=
    fun i => ⟨(hprefix i).choose,(hprefix i).choose_spec.2⟩
  have he (i : Fin (Fintype.card S)) : prod (w.take (i.val+1))=(f i).val :=
    (hprefix i).choose_spec.1
  obtain ⟨x,hx⟩ := K.nonempty
  have hl : Fintype.card {x : S // x ∉ K.carrier} < Fintype.card S :=
    Fintype.card_lt_of_injective_of_not_mem Subtype.val Subtype.val_injective
      (b:=x) (by rintro ⟨z,hz⟩; exact z.property (hz.symm ▸ hx))
  have hN : ¬ Function.Injective f := fun hi => by
    have hh := Fintype.card_le_of_injective f hi
    rw [Fintype.card_fin] at hh
    omega
  unfold Function.Injective at hN
  push_neg at hN
  obtain ⟨i,j,hij,hn⟩ := hN
  have repeat_prefix {i j : Fin (Fintype.card S)} (hlt : i.val < j.val) (hEq : f i=f j) : False := by
    let u := w.take (i.val+1)
    let mid := (w.take (j.val+1)).drop (i.val+1)
    have hh : u++mid=w.take (j.val+1) := by
      simpa only [u,mid,List.take_take,Nat.min_eq_left (Nat.succ_le_succ hlt.le)] using
        List.take_append_drop (i.val+1) (w.take (j.val+1))
    have hlen : mid.length=(j.val+1)-(i.val+1) := by
      simp only [mid,List.length_drop,List.length_take,Nat.min_eq_left (j.isLt.trans_le hw)]
    have hne : mid≠[] := fun h => by rw [h,List.length_nil] at hlen; omega
    obtain ⟨y,hy⟩ := prod_nonempty hne
    have ha : prod u * (y : WithOne S) = prod u := by
      rw [←hy,←prod_append,hh,he j]
      exact (congrArg (fun z : {x : S // x ∉ K.carrier} => (z.val : WithOne S)) hEq).symm.trans (he i).symm
    have habs (q : ℕ) : prod u * (y : WithOne S)^q = prod u := by
      induction q with
      | zero => rw [pow_zero,mul_one]
      | succ q ih => rw [pow_succ,←mul_assoc,ih,ha]
    obtain ⟨m,hm,hIdem⟩ := exists_pos_idempotent_pow (y : WithOne S)
    obtain ⟨z,hz⟩ := pow_positive_coe y hm
    rw [hz,←WithOne.coe_mul] at hIdem
    have hzI : z ∈ K.carrier := hAll z (Option.some.inj hIdem)
    have hProd : prod u ∈ (fun x : S => (x : WithOne S)) '' K.carrier := by
      have hh := habs m
      rw [hz] at hh
      rw [←hh]
      exact mul_left_mem K hzI _
    rw [he i] at hProd
    obtain ⟨z,hz,hE⟩ := hProd
    exact (f i).property (Option.some.inj hE ▸ hz)
  rcases lt_trichotomy i.val j.val with hlt|heq|hgt
  · exact repeat_prefix hlt hij
  · exact hn (Fin.ext heq)
  · exact repeat_prefix hgt hij.symm

theorem localGroup_iff_idempotents [Finite S] (K : MinimalIdeal S) :
    LocalGroup S ↔ ∀ e : S,e*e=e → e ∈ K.carrier := by
  constructor
  · intro h e he
    exact (K.allUnits_corner_iff he).mp (h e he)
  · intro h e he
    exact (K.allUnits_corner_iff he).mpr (h e he)

theorem idempotents_iff_no_two_chain [Finite S] (K : MinimalIdeal S) :
    (∀ e : S,e*e=e → e ∈ K.carrier) ↔ ¬ ∃ e f : S,e*e=e ∧ ProperBelow e f := by
  constructor
  · rintro h ⟨e,f,he,hf⟩
    exact ((K.transient_idempotent he).1.mpr ⟨f,hf⟩) (h e he)
  · intro h e he
    by_contra hout
    obtain ⟨f,_,hf⟩ := K.exists_proper_idempotent he hout
    exact h ⟨e,f,he,hf⟩

end P13.AppendixIdeal
