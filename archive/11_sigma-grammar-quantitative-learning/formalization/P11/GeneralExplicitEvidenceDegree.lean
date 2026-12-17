import P11.CFGLogRepresentativeDegree
import P11.BinaryRepClassification
import P11.NormalizedSliceDegree
import P11.WordEvidenceDegree

/-! The explicit upper bound of Theorem B for arbitrary finite
literal CFGs. Preserve a reachable typed occurrence through
pruning and positive normalization, then use the one-product
logarithmic representative certificate. -/

namespace P11.FixedTyping.GeneralCFG

open FreeMonoid AlignedBlocks NullableBinaryCFG DirectWordRec
open BinaryCFG (manuscriptSentinelDegree)

variable {A S : Type*} [Fintype A] [DecidableEq A] [Semigroup S] [Fintype S]
  [DecidableEq S]

local instance : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))

omit [Fintype A] [DecidableEq A] in
private theorem transfer_positive_reach {N : Type*}
    {R : NullableBinaryCFG N A} (X : R.Retained) : R.retained.Reach X := by
  obtain ⟨p⟩ := R.retained_trail X
  induction p with
  | root h => exact ⟨_,h,⟨.hole⟩⟩
  | snoc _ edge ih =>
    cases edge with
    | unit h => exact ih.child (.unit h)
    | left h =>
      obtain ⟨q⟩ := R.retained_productive _
      exact ih.child (.left h q)
    | right h =>
      obtain ⟨q⟩ := R.retained_productive _
      exact ih.child (.right h q)

/-- Exact exponent \(3d_s+2\) for the representatives of the binary
presentation, measured in the original size and thickness. -/
theorem representative_degree_from_general (K : MinimalIdeal S)
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s) (hF : FibreCondition K s) :
    ∃ c : ℕ, ∀ {N : Type*} [Fintype N] [DecidableEq N] (G : GeneralCFG N A)
      (T : ℕ) (_ : G.lang.Nonempty) (hS : PositiveWordSubst G.lang s), G.HasShort T →
      repThickness (wordSubst_extendTyping (G.binary_lang.symm ▸ hS :
        PositiveWordSubst G.binary.lang s)) ≤
      c*(G.normalizationBudget T)^(3*manuscriptSentinelDegree (Fintype.card S)+2) := by
  classical
  obtain ⟨r,D,hr,hD,bound⟩ := log_all_type_representatives_fixed_typing s onto K hF
  obtain ⟨c,cost⟩ := logAllTypesCost_degree (Fintype.card A) (Fintype.card S)
    r D (Nat.card K.carrier) 8 2
  refine ⟨c,?_⟩
  intro N _ _ G T hL hS hT
  let R := G.binary
  let b := G.normalizationBudget T
  let U := 2*G.presentationSize*max 1 T
  let H := R.retained.positive
  let J := BinaryCFG.trimReach H
  letI : Fintype R.Retained := Fintype.ofFinite _
  letI : Fintype (BinaryCFG.LiveLabel H) := Fintype.ofFinite _
  have hb : 1 ≤ b := by dsimp [b,normalizationBudget]; omega
  have hb' : G.presentationSize ≤ b := by dsimp [b,normalizationBudget]; omega
  have hU : U ≤ 2*b^2 := by
    rw [pow_two,← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hb')
      (max_le hb (by dsimp [b,normalizationBudget]; omega))
  have hUpos : 1 ≤ U := Nat.mul_pos
    (Nat.mul_pos (by decide) (G.size_pos hL)) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hc : Fintype.card (BinaryCFG.LiveLabel H) ≤ 8*b := by
    have hh : Fintype.card (BinaryCFG.LiveLabel H) ≤ Fintype.card R.Retained :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    exact hh.trans ((G.normalized_size_and_thickness hL hT).2.1.trans
      (Nat.mul_le_mul_left _ hb'))
  have hSR : PositiveWordSubst R.lang s := G.binary_lang.symm ▸ hS
  have hSR' : PositiveWordSubst R.retained.lang s := R.retained_lang.symm ▸ hSR
  have hJ : PositiveWordSubst J.lang s :=
    (BinaryCFG.trimReach_lang H).symm ▸ R.retained.positive_wordSubst hSR'
  have hshortJ : BinaryCFG.HasShort J U :=
    BinaryCFG.trimReach_short (G.retained_positive_hasShort hL hT)
  have hreduced : ∀ {X}, J.Parse X → J.Reach X :=
    fun {X} p => BinaryCFG.trimReach_reachable X ⟨p⟩
  apply repThickness_le (wordSubst_extendTyping hSR)
  intro X
  obtain ⟨q⟩ := (R.typed (extendTyping s)).retained_productive X
  let p := q.forgetRetained.eraseTypes
  let hrch := X.property.2.eraseTypes
  let Y : R.Retained := ⟨X.val.1,⟨⟨p⟩,hrch⟩⟩
  let p' := p.retain hrch
  have hpq : p'.yield = q.yield := by simp [p',p]
  have hsame (v : (R.refinement (extendTyping s)).Parse X) :
      WordDist R.lang (ofList v.yield) (ofList q.yield) := by
    simpa using X.property.2.same_distribution (wordSubst_extendTyping hSR)
      v.forgetRetained q.forgetRetained
  by_cases hn : p'.yield = []
  · exact ⟨ofList q.yield,⟨refinement_yield_type q,hsame⟩,
      by simp [← hpq,hn]⟩
  obtain ⟨pos,hpos⟩ := p'.toPositive hn
  have hreach : H.Reach Y := (transfer_positive_reach Y).toPositive
  let focus := pos.restrictReach hreach
  have he : focus.yield = q.yield := (pos.restrictReach_yield hreach).trans (hpos.trans hpq)
  obtain ⟨w,hw,hl,hty,hd⟩ := bound J hJ hreduced U hUpos hshortJ focus
  rw [he] at hty hd
  change WordDist (BinaryCFG.trimReach H).lang (ofList q.yield) (ofList w) at hd
  rw [BinaryCFG.trimReach_lang] at hd
  have hne {v : List A} (hv : v ≠ []) : ofList v ≠ 1 := fun h => hv (ofList.injective h)
  have hd' := (R.retained.positive_dist_iff (hne (hpq ▸ hn)) (hne hw)).mp hd
  rw [R.retained_lang] at hd'
  exact ⟨ofList w,⟨hty.trans (refinement_yield_type q), fun v => (hsame v).trans hd'⟩,
    hl.trans (cost b _ _ hb hc hU)⟩

/-- The main explicit degree \(3d_s+4\) for the original arbitrary
CFG, with the current reconstruction and first-repeat learner.
The membership procedure is still an interface, not a time bound. -/
private theorem explicit_word_evidence_degree_max [DecidableEq (FreeMonoid A)] (K : MinimalIdeal S)
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s) (hF : FibreCondition K s) :
    ∃ c : ℕ, ∀ {N : Type*} [Fintype N] [DecidableEq N] (G : GeneralCFG N A)
      (T : ℕ) (_ : G.lang.Nonempty) (_ : PositiveWordSubst G.lang s), G.HasShort T →
      ∀ (accept : Finset (FreeMonoid A) → FreeMonoid A → Bool)
        (haccept : ∀ D w, accept D w = true ↔ w ∈ (grammar (extendTyping s)
          (D : Set (FreeMonoid A))).lang),
      ∃ F σ, Characteristic (extendTyping s) G.lang F ∧
        SemanticLock (wordMachine (extendTyping s) accept haccept).hyp
          (wordMachine (extendTyping s) accept haccept).lang G.lang σ ∧
        (∑ w ∈ F, datumCost w) ≤
          c*(G.normalizationBudget T)^(3*manuscriptSentinelDegree (Fintype.card S)+4) ∧
        (σ.map datumCost).sum ≤
          c*(G.normalizationBudget T)^(3*manuscriptSentinelDegree (Fintype.card S)+4) := by
  obtain ⟨c,rep⟩ := representative_degree_from_general K s onto hF
  let L := 8*Fintype.card (WithOne S)^2
  refine ⟨(2*L+1)*(L+1)*(c+1),?_⟩
  intro N _ _ G T hL hS hT accept haccept
  have hb : 1 ≤ G.normalizationBudget T := by dsimp [normalizationBudget]; omega
  have hL' : G.binary.lang.Nonempty := G.binary_lang.symm ▸ hL
  have hS' : PositiveWordSubst G.binary.lang s := G.binary_lang.symm ▸ hS
  have hsz : G.binaryTable.presentationSize ≤ 8*G.normalizationBudget T :=
    G.binary_size_bound.trans (Nat.mul_le_mul_left _ (by dsimp [normalizationBudget]; omega))
  obtain ⟨F,σ,hF,hσ,hc,hlock⟩ := wordEvidence_degree_add_two G.binaryTable _ hL'
    (wordSubst_extendTyping hS') hb hsz (rep G T hL hS hT) accept haccept
  rw [G.binary_lang] at hF hσ
  exact ⟨F,σ,hF,hσ,hc,hlock⟩

omit [Fintype A] [DecidableEq A] in
private theorem plus_one_cost (w : FreeMonoid A) : w.length+1 ≤ 2*datumCost w := by
  have h := le_max_right 1 w.length
  have h' := le_max_left 1 w.length
  unfold datumCost
  omega

omit [Fintype A] [DecidableEq A] in
private theorem plus_one_sequence (σ : List (FreeMonoid A)) :
    (σ.map (fun w => w.length+1)).sum ≤ 2*(σ.map datumCost).sum := by
  induction σ with
  | nil => simp
  | cons w σ ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (plus_one_cost w) ih

/-- The explicit upper exponent on the manuscript's current cost,
which charges the word length plus one per occurrence. -/
theorem explicit_word_evidence_degree [DecidableEq (FreeMonoid A)] (K : MinimalIdeal S)
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s) (hF : FibreCondition K s) :
    ∃ c : ℕ, ∀ {N : Type*} [Fintype N] [DecidableEq N] (G : GeneralCFG N A)
      (T : ℕ) (_ : G.lang.Nonempty) (_ : PositiveWordSubst G.lang s), G.HasShort T →
      ∀ (accept : Finset (FreeMonoid A) → FreeMonoid A → Bool)
        (haccept : ∀ D w, accept D w = true ↔ w ∈ (grammar (extendTyping s)
          (D : Set (FreeMonoid A))).lang),
      ∃ F σ, Characteristic (extendTyping s) G.lang F ∧
        SemanticLock (wordMachine (extendTyping s) accept haccept).hyp
          (wordMachine (extendTyping s) accept haccept).lang G.lang σ ∧
        (∑ w ∈ F, (w.length+1)) ≤
          c*(G.normalizationBudget T)^(3*manuscriptSentinelDegree (Fintype.card S)+4) ∧
        (σ.map (fun w => w.length+1)).sum ≤
          c*(G.normalizationBudget T)^(3*manuscriptSentinelDegree (Fintype.card S)+4) := by
  obtain ⟨c,bound⟩ := explicit_word_evidence_degree_max K s onto hF
  refine ⟨2*c,?_⟩
  intro N _ _ G T hL hS hT accept haccept
  obtain ⟨F,σ,hF,hσ,hc,hlock⟩ := bound G T hL hS hT accept haccept
  have hf : (∑ w ∈ F, (w.length+1)) ≤ 2*(∑ w ∈ F, datumCost w) :=
    (Finset.sum_le_sum (fun w _ => plus_one_cost w)).trans_eq (Finset.mul_sum ..).symm
  exact ⟨F,σ,hF,hσ,hf.trans ((Nat.mul_le_mul_left 2 hc).trans_eq (Nat.mul_assoc ..).symm),
    (plus_one_sequence σ).trans ((Nat.mul_le_mul_left 2 hlock).trans_eq (Nat.mul_assoc ..).symm)⟩

end P11.FixedTyping.GeneralCFG
