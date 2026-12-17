import P11.NullableCFGThickness
import P11.CFGRepresentativePolynomial
import P11.TransientFibreCondition

/-! Transfer the polynomial representative theorem to the four rule
forms including empty rules. This certificate is about representative
length, not the subsequent word learner or arbitrary right-hand sides. -/

namespace P11.FixedTyping.NullableBinaryCFG

open FreeMonoid BinaryCFG

/-- Given the ordinary shortest-yield bound T of an already binary
presentation, every reachable parse (including an empty yield) has a
short word of the same type and the same full distribution in the
original language. The constants are chosen before the grammar. -/
theorem polynomial_representatives
    {A S : Type*} [Fintype A] [Semigroup S] [Fintype S] [DecidableEq S] [Nonempty S]
    (K : MinimalIdeal S) (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (hF : FibreCondition K s) :
    ∃ c d : ℕ, ∀ {N : Type*} [Fintype N] (G : NullableBinaryCFG N A),
      PositiveWordSubst G.lang s →
      ∀ T, G.HasShort T → ∀ {X} (p : G.Parse X), G.Reach X →
      ∃ w : List A, w.length ≤ c * (Fintype.card N + T + 2)^d ∧
        extendTyping s (ofList w) = extendTyping s (ofList p.yield) ∧
        WordDist G.lang (ofList p.yield) (ofList w) := by
  classical
  have hbad (e : S) (he : e * e = e)
      (h : ¬ (letI := Corner.monoid e he; ∀ x : Corner e, IsUnit x)) :
      CommFibre s e :=
    hF e he (fun hk => h ((K.allUnits_corner_iff he).mpr hk))
  obtain ⟨c, d, bound⟩ := AlignedBlocks.polynomial_representatives_of_bad_fibres s onto hbad
  refine ⟨c, 2*d, ?_⟩
  intro N _ G hSub T hs X p hReach
  by_cases hp : p.yield = []
  · refine ⟨[], Nat.zero_le _, by rw [hp], ?_⟩
    rw [hp]
    exact WordDist.refl _
  let Gp := G.positive
  let H := trimReach Gp
  letI : Fintype (LiveLabel Gp) := Fintype.ofFinite _
  have hcard : Fintype.card (LiveLabel Gp) ≤ Fintype.card N :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  let U := (Fintype.card N + 1) * (T + 1)
  have hU : 1 ≤ U := by
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hU' : Fintype.card N * max 1 T ≤ U := by
    refine Nat.mul_le_mul (Nat.le_succ _) (max_le ?_ ?_)
    · exact Nat.succ_pos _
    · exact Nat.le_succ _
  have hshort : BinaryCFG.HasShort H U := by
    apply trimReach_short
    intro X u
    obtain ⟨v, hv⟩ := G.positive_hasShort hs u
    exact ⟨v, hv.trans hU'⟩
  have hsub : PositiveWordSubst H.lang s := by
    rw [show H.lang = Gp.lang from trimReach_lang Gp]
    exact G.positive_wordSubst hSub
  obtain ⟨q, hq⟩ := p.toPositive hp
  let q' := q.restrictReach hReach.toPositive
  have hq' : q'.yield = p.yield := (q.restrictReach_yield hReach.toPositive).trans hq
  have hr : ∀ {X : LiveLabel Gp}, H.Parse X → H.Reach X :=
    fun {Y} v => trimReach_reachable Y ⟨v⟩
  obtain ⟨w, hw, hlen, hval, hdist⟩ := bound H hsub hr U hU hshort q'
  have hsum : Fintype.card (LiveLabel Gp) + U + 1 ≤ (Fintype.card N + T + 2)^2 := by
    calc
      _ ≤ Fintype.card N + U + 1 := by omega
      _ = (Fintype.card N + 1) * (T + 2) := by
        simp only [U, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        omega
      _ ≤ _ := by
        rw [pow_two]
        exact Nat.mul_le_mul (by omega) (by omega)
  have hlen' : w.length ≤ c * (Fintype.card N + T + 2)^(2*d) := by
    rw [pow_mul]
    exact hlen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum d))
  rw [hq'] at hval hdist
  change WordDist (trimReach Gp).lang (ofList p.yield) (ofList w) at hdist
  rw [trimReach_lang] at hdist
  have hpos {v : List A} (h : v ≠ []) : ofList v ≠ (1 : FreeMonoid A) :=
    fun e => h (congrArg FreeMonoid.toList e)
  exact ⟨w, hlen', hval, (G.positive_dist_iff (hpos hp) (hpos hw)).mp hdist⟩

end P11.FixedTyping.NullableBinaryCFG
