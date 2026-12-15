import KuriyamaMathlib.Foundation.TransientIdempotent

/-! The two consequences of (F) for local products. Work with an
arbitrary list of local elements, not just a matched gap/nonunit list. -/

namespace KuriyamaMathlib.Foundation.FixedTyping

variable {A S : Type*} [Semigroup S]

def FibreCondition (K : MinimalIdeal S) (s : PosWord A →ₙ* S) : Prop :=
  ∀ e : S, e * e = e → e ∉ K.carrier → CommFibre s e

def LocalGroup (S : Type*) [Semigroup S] : Prop :=
  ∀ (e : S) (he : e * e = e), letI := Corner.monoid e he; ∀ x : Corner e, IsUnit x

theorem LocalGroup.fibreCondition [Finite S] (h : LocalGroup S)
    (K : MinimalIdeal S) (s : PosWord A →ₙ* S) : FibreCondition K s := by
  intro e he ht
  exact (ht ((K.allUnits_corner_iff he).mp (h e he))).elim

theorem FibreCondition.idempotent_unique {K : MinimalIdeal S} {s : PosWord A →ₙ* S}
    (hF : FibreCondition K s) (onto : Function.Surjective s) {e f : S}
    (he : e * e = e) (hf : f * f = f) (ht : f ∉ K.carrier) (hfe : f * e = f) :
    f = e :=
  idempotent_eq_of_absorption s onto e f he hf hfe (hF f hf ht)

section ListOfLocalElements

variable {M : Type*} [Monoid M] [DecidablePred (fun x : M => IsUnit x)]

/-- Attach each unit run to its following nonunit, keeping the final
unit run as a separate suffix. The accumulator starts at the identity. -/
private def packNonunits (acc : M) : List M → List (M × M) × M
  | [] => ([], acc)
  | x :: xs =>
      if IsUnit x then packNonunits (acc * x) xs
      else let p := packNonunits 1 xs
           ((acc, x) :: p.1, p.2)

private theorem packNonunits_spec (xs : List M) (acc : M) :
    let p := packNonunits acc xs
    (p.1.map (fun x => x.1 * x.2)).prod * p.2 = acc * xs.prod ∧
    p.1.length = (xs.filter fun x => !decide (IsUnit x)).length ∧
    (∀ x ∈ p.1, ¬ IsUnit x.2) := by
  induction xs generalizing acc with
  | nil => simp [packNonunits]
  | cons x xs ih =>
    dsimp only
    by_cases hx : IsUnit x
    · simpa [packNonunits, hx, mul_assoc] using ih (acc * x)
    · simp [packNonunits, hx, mul_assoc]
      obtain ⟨hprod, hlen, hall⟩ := ih 1
      refine ⟨?_, hlen, fun a b h => hall (a, b) h⟩
      simpa only [one_mul, mul_assoc] using congrArg (fun z => acc * (x * z)) hprod

end ListOfLocalElements

/-- Lemma 5.1(ii), with the manuscript's |S|+1 threshold on the number
of nonunits in the input list. The conclusion is membership in eKe:
the product is in the corner and its value lies in K. -/
theorem FibreCondition.local_product_mem_minimal [Fintype S] [DecidableEq S]
    {K : MinimalIdeal S} {s : PosWord A →ₙ* S}
    (hF : FibreCondition K s) (onto : Function.Surjective s) {e : S}
    (he : e * e = e) (xs : List (Corner e)) :
    letI := Corner.monoid e he
    letI : DecidablePred (fun x : Corner e => IsUnit x) := Classical.decPred _
    Fintype.card S + 1 ≤ (xs.filter fun x => !decide (IsUnit x)).length →
    xs.prod.val ∈ K.carrier := by
  classical
  letI := Corner.monoid e he
  intro hcount
  let p := packNonunits 1 xs
  obtain ⟨hprod, hlen, hnon⟩ := packNonunits_spec xs (1 : Corner e)
  have hc : Fintype.card S < p.1.length := by
    change Fintype.card S < (packNonunits 1 xs).1.length
    rw [hlen]
    exact hcount
  have h := corner_interleaved_mem_ideal s onto K.carrier K.mul_mem_left K.mul_mem_right
    hF e he p.1 p.2 hnon hc
  change ((p.1.map (fun x => x.1 * x.2)).prod * p.2).val ∈ K.carrier at h
  change (p.1.map (fun x => x.1 * x.2)).prod * p.2 = 1 * xs.prod at hprod
  simpa only [hprod, one_mul] using h

end KuriyamaMathlib.Foundation.FixedTyping
