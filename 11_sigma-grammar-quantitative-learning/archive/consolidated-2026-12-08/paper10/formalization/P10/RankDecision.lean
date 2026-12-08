import P10.RankedBounds

namespace P10

section
variable {S : Signature.{0}} {A : Type} [Fintype S.Symbol] [Fintype A] [DecidableEq A]

private def valueRanks (ρ : A → Nat) : Finset Nat := Finset.univ.image ρ

def compactRank (ρ : A → Nat) (a : A) : Nat :=
    ((valueRanks ρ).filter (· < ρ a)).card

omit [DecidableEq A] in
theorem compactRank_lt_card (ρ : A → Nat) (a : A) :
    compactRank ρ a < Fintype.card A := by
  have hw : ρ a ∈ valueRanks ρ := Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  have hsub : (valueRanks ρ).filter (· < ρ a) ⊂ valueRanks ρ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩
    intro he
    have hh : ρ a ∈ (valueRanks ρ).filter (· < ρ a) := he.symm ▸ hw
    exact Nat.lt_irrefl _ (Finset.mem_filter.mp hh).2
  exact (Finset.card_lt_card hsub).trans_le (by simpa [valueRanks] using (Finset.card_image_le (s := (Finset.univ : Finset A)) (f := ρ)))

omit [DecidableEq A] in
theorem compactRank_strict (ρ : A → Nat) {a b : A} (h : ρ a < ρ b) :
    compactRank ρ a < compactRank ρ b := by
  have hw : ρ a ∈ (valueRanks ρ).filter (· < ρ b) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,h⟩
  have hsub : (valueRanks ρ).filter (· < ρ a) ⊂ (valueRanks ρ).filter (· < ρ b) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro x hx
      obtain ⟨hx,hxa⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx,hxa.trans h⟩
    · intro he
      have hh : ρ a ∈ (valueRanks ρ).filter (· < ρ a) := he.symm ▸ hw
      exact Nat.lt_irrefl _ (Finset.mem_filter.mp hh).2
  exact Finset.card_lt_card hsub

omit [DecidableEq A] in
theorem compactRank_eq (ρ : A → Nat) {a b : A} (h : ρ a = ρ b) :
    compactRank ρ a = compactRank ρ b := by simp [compactRank,h]

omit [DecidableEq A] in
theorem compactRank_weak (ρ : A → Nat) {a b : A} (h : ρ a ≤ ρ b) :
    compactRank ρ a ≤ compactRank ρ b := by
  rcases lt_or_eq_of_le h with h | h
  · exact (compactRank_strict ρ h).le
  · exact (compactRank_eq ρ h).le

omit [Fintype S.Symbol] [DecidableEq A] in
theorem exists_bounded_costRanking (a : Algebra S A) :
    (∃ ρ : A → Nat, CostRanking a ρ) ↔
      ∃ ρ : A → Fin (Fintype.card A), CostRanking a (fun x => (ρ x).val) := by
  constructor
  · rintro ⟨ρ,hρ⟩
    refine ⟨fun x => ⟨compactRank ρ x,compactRank_lt_card ρ x⟩,?_⟩
    intro f v
    obtain ⟨J,hJ,hE⟩ := hρ f v
    have hw : ∀ i, i ∉ J → compactRank ρ (v i) ≤ compactRank ρ (a.op f v) := by
      intro i hi
      rcases lt_or_eq_of_le (hJ.weak i hi) with h | h
      · exact (compactRank_strict ρ h).le
      · exact (compactRank_eq ρ h).le
    have hs (i) (hi : i ∉ J) (he : compactRank ρ (v i) = compactRank ρ (a.op f v)) :
        ρ (v i) = ρ (a.op f v) := by
      rcases lt_or_eq_of_le (hJ.weak i hi) with h | h
      · exact False.elim ((Nat.ne_of_lt (compactRank_strict ρ h)) he)
      · exact h
    exact ⟨J,⟨hJ.free,hw⟩,fun i j hi hj e1 e2 => hE i j hi hj (hs i hi e1) (hs j hj e2)⟩
  · rintro ⟨ρ,hρ⟩
    exact ⟨_,hρ⟩

private def boundedCostRankingDecidable (a : Algebra S A) (ρ : A → Nat) :
    Decidable (CostRanking a ρ) := by
  unfold CostRanking
  refine @Fintype.decidableForallFintype _ _ ?_ inferInstance
  intro f
  refine @Fintype.decidableForallFintype _ _ ?_ inferInstance
  intro v
  refine @Fintype.decidableExistsFintype _ _ ?_ inferInstance
  intro J
  haveI : Decidable (ValidRank a ρ f v J) := by
    haveI : Decidable (JointlyFree a f v J) := by unfold JointlyFree; infer_instance
    apply decidable_of_iff (JointlyFree a f v J ∧ ∀ i, i ∉ J → ρ (v i) ≤ ρ (a.op f v))
    constructor
    · exact fun ⟨hf,hw⟩ => ⟨hf,hw⟩
    · exact fun h => ⟨h.free,h.weak⟩
  infer_instance

def costRankingExistsDecidable (a : Algebra S A) :
    Decidable (∃ ρ : A → Nat, CostRanking a ρ) := by
  letI : ∀ ρ : A → Fin (Fintype.card A), Decidable (CostRanking a (fun x => (ρ x).val)) :=
    fun _ => boundedCostRankingDecidable _ _
  exact decidable_of_iff _ (exists_bounded_costRanking a).symm

end

end P10
