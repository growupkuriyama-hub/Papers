import P13.DiagonalRepresentative
import P13.NormalShortExterior

/-! Transport the positive binary bound into the exact retained
type refinement of a nullable rule table. The empty type has the
unique word epsilon. The size parameter counts the actual rules,
rather than all syntactically possible right-hand sides. -/
namespace P13.OneHole
open P11 P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod
open P11.FixedTyping.NullableBinaryCFG FreeMonoid

variable {A S : Type*} [Semigroup S] [Fintype S] [Fintype A]
local instance : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))

theorem diagonal_repThickness_rule_table (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (hF : FibreCondition K s) :
    ∃ c : ℕ, ∀ {N : Type*} [Fintype N] (R : RuleTable N A)
      (hS : PositiveWordSubst R.raw.lang s) {T : ℕ} (_ : 0<T),
      BinaryCFG.HasShort R.raw.retained.positive T →
      repThickness (wordSubst_extendTyping hS) ≤ c*R.presentationSize^4*T^3 := by
  classical
  obtain ⟨c,hRep⟩ := diagonal_representative_bound K s onto hF
  refine ⟨c,?_⟩
  intro N _ R hS T hT hShort
  let H := R.raw.retained.positive
  let J := BinaryCFG.trimReach H
  letI : Fintype R.raw.Retained := Fintype.ofFinite _
  letI : Fintype (BinaryCFG.LiveLabel H) := Fintype.ofFinite _
  have hJ : PositiveWordSubst J.lang s :=
    (BinaryCFG.trimReach_lang H).symm ▸ R.raw.retained.positive_wordSubst (R.raw.retained_lang.symm ▸ hS)
  have hShort' : BinaryCFG.HasShort J T := BinaryCFG.trimReach_short hShort
  let short : ShortChoice J T := chooseShort hShort'
  have hc : Fintype.card (BinaryCFG.LiveLabel H)≤R.presentationSize :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans (retained_table_counts R).1
  apply repThickness_le (wordSubst_extendTyping hS)
  intro X
  obtain ⟨q⟩ := (R.raw.typed (extendTyping s)).retained_productive X
  let p := q.forgetRetained.eraseTypes
  let hrch := X.property.2.eraseTypes
  let Y : R.raw.Retained := ⟨X.val.1,⟨⟨p⟩,hrch⟩⟩
  let p' := p.retain hrch
  have hpq : p'.yield=q.yield := by simp [p',p]
  have hSame (v : (R.raw.refinement (extendTyping s)).Parse X) :
      WordDist R.raw.lang (ofList v.yield) (ofList q.yield) := by
    simpa using X.property.2.same_distribution (wordSubst_extendTyping hS)
      v.forgetRetained q.forgetRetained
  by_cases hn : p'.yield=[]
  · exact ⟨ofList q.yield,⟨refinement_yield_type q,hSame⟩,by simp [←hpq,hn]⟩
  obtain ⟨pos,hpos⟩ := p'.toPositive hn
  have hreach : H.Reach Y := (P13.ShortExterior.retained_reaches Y).toPositive
  let focus := pos.restrictReach hreach
  have hy : focus.yield=q.yield := (pos.restrictReach_yield hreach).trans (hpos.trans hpq)
  obtain ⟨Z,hZ,⟨outer⟩⟩ := BinaryCFG.trimReach_reachable _ ⟨focus⟩
  obtain ⟨w,hw,hd,ht,hLen⟩ := hRep focus outer hZ hJ short hT
  rw [hy] at hd ht
  change WordDist (BinaryCFG.trimReach H).lang (ofList q.yield) w at hd
  rw [BinaryCFG.trimReach_lang] at hd
  have hne : ofList q.yield≠1 := fun h => hn (hpq.trans (ofList.injective h))
  have hd' := (R.raw.retained.positive_dist_iff hne hw).mp hd
  rw [R.raw.retained_lang] at hd'
  refine ⟨w,⟨ht.trans (refinement_yield_type q),fun v => (hSame v).trans hd'⟩,?_⟩
  exact hLen.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)))

end P13.OneHole
