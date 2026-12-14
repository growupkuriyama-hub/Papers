import P13.AppendixIntrinsicRees
import P13.AppendixSlidingTyping
import P13.AppendixSlidingIdempotents
import P13.AppendixBinaryAligned

/-! Appendix B.3, including the intrinsic Rees representation and
the reverse lifting of a proper pair of idempotents. -/
namespace P13.AppendixSliding

open P11.FixedTyping
open P13.AppendixIdeal
universe u v
variable {A : Type u} {S : Type v} [Semigroup S]

def DeterminedAt (s : PosWord A →ₙ* S) (k : ℕ) : Prop :=
  ∃ (H : Type v) (inst : Group H),
    letI := inst
    Finite H ∧ ∃ ν : List A → H, ∀ u w : FreeMonoid A,
      signature k ν u.toList=signature k ν w.toList →
        extendTyping s u=extendTyping s w

def Determined (s : PosWord A →ₙ* S) : Prop := ∃ k>0, DeterminedAt s k

theorem ideal_has_idempotent [Fintype S] (K : MinimalIdeal S) :
    ∃ e ∈ K.carrier,e*e=e := by
  obtain ⟨x,hx⟩ := K.nonempty
  letI : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
  obtain ⟨n,hn,hI⟩ := exists_pos_idempotent_pow (x : WithOne S)
  obtain ⟨e,he⟩ := pow_positive_coe x hn
  rw [he,←WithOne.coe_mul] at hI
  have hK : (x : WithOne S)^n ∈ (fun x : S => (x : WithOne S)) '' K.carrier := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ']
    exact mul_right_mem K hx _
  rw [he] at hK
  obtain ⟨y,hy,hy'⟩ := hK
  exact ⟨e,Option.some.inj hy' ▸ hy,Option.some.inj hI⟩

theorem determined_at_card [Fintype S] (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (hAll : ∀ e : S,e*e=e → e ∈ K.carrier) : DeterminedAt s (Fintype.card S) := by
  obtain ⟨e,heK,he⟩ := ideal_has_idempotent K
  letI : Nonempty S := ⟨e⟩
  have hk : 0 < Fintype.card S := Fintype.card_pos
  let G := P13.AppendixRees.Intrinsic.cornerGroup K e he heK
  letI := G
  let hK := positiveValue_enters K hAll s e hk
  let R := P13.AppendixRees.Intrinsic.rees (he:=he) (heK:=heK)
  let i₀ := P13.AppendixRees.Intrinsic.rowBase K e he heK
  let j₀ := P13.AppendixRees.Intrinsic.colBase K e he heK
  let ν := P13.AppendixRees.factor R (positiveValue s e) (Fintype.card S) hK i₀
  refine ⟨Corner e,G,inferInstance,ν,?_⟩
  intro u w hEq
  by_cases hu : u.toList=[]
  · have hw := short_congr (congrArg Prod.fst hEq) (show u.toList.length < 2*Fintype.card S by simp [hu]; omega)
    rw [FreeMonoid.toList.injective hw]
  · by_cases hw : w.toList=[]
    · have hEq' := short_congr (congrArg Prod.fst hEq.symm) (show w.toList.length < 2*Fintype.card S by simp [hw]; omega)
      rw [FreeMonoid.toList.injective hEq']
    · have hV := values_congr_of_coordinates R s e hk hK i₀ j₀ hEq
      rw [positiveValue_pos s e hu,positiveValue_pos s e hw] at hV
      have hX : extendTyping s u = (s (positiveWord u.toList hu) : WithOne S) := by
        rw [← extendTyping_pos]
        simp [positiveWord]
      have hY : extendTyping s w = (s (positiveWord w.toList hw) : WithOne S) := by
        rw [← extendTyping_pos]
        simp [positiveWord]
      rw [hX,hY,hV]

theorem no_idempotent_pair_of_determined [Finite A] (s : PosWord A →ₙ* S)
    (hs : Function.Surjective s) (h : Determined s) :
    ¬ ∃ e f : S,e*e=e ∧ ProperBelow e f := by
  obtain ⟨k,_,H,hG,hF,ν,hEq⟩ := h
  letI := hG
  letI := hF
  let ϕ := Image.positiveMap k ν
  have ho : Function.Surjective ϕ := Image.positiveMap_onto k ν
  have hsEq {u w : PosWord A} (hh : ϕ u=ϕ w) : s u=s w := by
    have hOld := hEq u.val w.val (congrArg Subtype.val hh)
    rw [extendTyping_pos,extendTyping_pos] at hOld
    exact Option.some.inj hOld
  let f : Image true k ν →ₙ* S :=
    { toFun := fun c => s (ho c).choose
      map_mul' := fun c d => by
        have hh : ϕ (ho (c*d)).choose=ϕ ((ho c).choose*(ho d).choose) := by
          rw [(ho (c*d)).choose_spec,map_mul,(ho c).choose_spec,(ho d).choose_spec]
        exact (hsEq hh).trans (map_mul s _ _) }
  have hsur : Function.Surjective f := by
    intro y
    obtain ⟨w,hw⟩ := hs y
    refine ⟨ϕ w,?_⟩
    exact (hsEq (ho (ϕ w)).choose_spec).trans hw
  rintro ⟨e,b,he,hb⟩
  exact no_pair_surjective f hsur Image.comparable_false e b he hb

local instance : Semigroup Bool := P13.AppendixBinary.orSemigroup

def ContainsUOne (S : Type*) [Semigroup S] : Prop :=
  ∃ f : Bool →ₙ* S, Function.Injective f

theorem containsUOne_iff :
    ContainsUOne S ↔ ∃ e f : S,e*e=e ∧ ProperBelow e f := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨f false,f true,(map_mul f false false).symm,?_⟩
    refine ⟨(map_mul f true true).symm,fun h => (by decide : (true : Bool) ≠ false) (hf h),?_,?_⟩
    · exact (map_mul f false true).symm
    · exact (map_mul f true false).symm
  · rintro ⟨e,b,he,hb⟩
    let m : Bool →ₙ* S :=
      { toFun := fun x => if x then b else e
        map_mul' := fun x y => by
          cases x <;> cases y
          · exact he.symm
          · exact hb.2.2.1.symm
          · exact hb.2.2.2.symm
          · exact hb.1.symm }
    refine ⟨m,?_⟩
    intro x y heq
    cases x <;> cases y
    · rfl
    · exact (hb.2.1 heq.symm).elim
    · exact (hb.2.1 heq).elim
    · rfl

theorem four_local_group_criteria [Finite A] [Fintype S] (K : MinimalIdeal S)
    (s : PosWord A →ₙ* S) (hs : Function.Surjective s) :
    (LocalGroup S ↔ ¬ContainsUOne S) ∧
    (LocalGroup S ↔ (∀ e : S,e*e=e → e ∈ K.carrier)) ∧
    (LocalGroup S ↔ Determined s) ∧
    ((∀ e : S,e*e=e → e ∈ K.carrier) → DeterminedAt s (Fintype.card S)) := by
  have hId := localGroup_iff_idempotents K
  have hPair := idempotents_iff_no_two_chain K
  refine ⟨hId.trans (hPair.trans (not_congr containsUOne_iff).symm),hId,?_,determined_at_card K s⟩
  constructor
  · intro h
    obtain ⟨x,_⟩ := K.nonempty
    letI : Nonempty S := ⟨x⟩
    exact ⟨Fintype.card S,Fintype.card_pos,determined_at_card K s (hId.mp h)⟩
  · intro h
    exact hId.mpr (hPair.mpr (no_idempotent_pair_of_determined s hs h))

end P13.AppendixSliding
