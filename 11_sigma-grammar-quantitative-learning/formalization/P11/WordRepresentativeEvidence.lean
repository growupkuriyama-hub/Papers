import P11.WordCharacteristicSample
import P11.NullableCFGRepresentatives

/-! Connect length bounds on the original CFG to the exact retained
type refinement used by the word learner. -/

namespace P11.FixedTyping.NullableBinaryCFG

open FreeMonoid

variable {N A M : Type*} [Monoid M]

abbrev TypedRetained (G : NullableBinaryCFG N A) (s : FreeMonoid A →* M) :=
  (G.typed s).Retained

abbrev refinement (G : NullableBinaryCFG N A) (s : FreeMonoid A →* M) :=
  (G.typed s).retained

theorem refinement_lang (G : NullableBinaryCFG N A) (s : FreeMonoid A →* M) :
    (G.refinement s).lang = G.lang :=
  (G.typed s).retained_lang.trans (G.typed_lang s)

@[simp] theorem refinement_yield_type {G : NullableBinaryCFG N A}
    {s : FreeMonoid A →* M} {X : G.TypedRetained s}
    (p : (G.refinement s).Parse X) :
    s (ofList p.yield) = X.val.2 := by
  simpa using p.forgetRetained.yield_type

def IsRepresentative (G : NullableBinaryCFG N A) (s : FreeMonoid A →* M)
    (X : G.TypedRetained s) (w : FreeMonoid A) : Prop :=
  s w = X.val.2 ∧ ∀ p : (G.refinement s).Parse X, WordDist G.lang (ofList p.yield) w

theorem exists_representative {G : NullableBinaryCFG N A} {s : FreeMonoid A →* M}
    (hS : WordSubst G.lang s) (X : G.TypedRetained s) :
    ∃ w, G.IsRepresentative s X w := by
  obtain ⟨q⟩ := (G.typed s).retained_productive X
  refine ⟨ofList q.yield, (refinement_yield_type q), fun p => ?_⟩
  simpa using X.property.2.same_distribution hS p.forgetRetained q.forgetRetained

private theorem repLengths_nonempty {G : NullableBinaryCFG N A}
    {s : FreeMonoid A →* M} (hS : WordSubst G.lang s) (X : G.TypedRetained s) :
    ∃ n, ∃ w, G.IsRepresentative s X w ∧ w.length = n := by
  obtain ⟨w, hw⟩ := exists_representative hS X
  exact ⟨_, w, hw, rfl⟩

noncomputable def repLength {G : NullableBinaryCFG N A} {s : FreeMonoid A →* M}
    (hS : WordSubst G.lang s) (X : G.TypedRetained s) : ℕ := by
  classical
  exact Nat.find (repLengths_nonempty hS X)

theorem repLength_spec {G : NullableBinaryCFG N A} {s : FreeMonoid A →* M}
    (hS : WordSubst G.lang s) (X : G.TypedRetained s) :
    ∃ w, G.IsRepresentative s X w ∧ w.length = repLength hS X := by
  classical
  exact Nat.find_spec (repLengths_nonempty hS X)

theorem repLength_min {G : NullableBinaryCFG N A} {s : FreeMonoid A →* M}
    (hS : WordSubst G.lang s) {X : G.TypedRetained s} {w : FreeMonoid A}
    (h : G.IsRepresentative s X w) : repLength hS X ≤ w.length := by
  classical
  exact Nat.find_min' (repLengths_nonempty hS X) ⟨w, h, rfl⟩

noncomputable instance [Finite N] [Finite M] {G : NullableBinaryCFG N A}
    {s : FreeMonoid A →* M} : Fintype (G.TypedRetained s) :=
  Fintype.ofFinite _

noncomputable def repThickness [Finite N] [Finite M]
    {G : NullableBinaryCFG N A} {s : FreeMonoid A →* M}
    (hS : WordSubst G.lang s) : ℕ :=
  Finset.univ.sup (repLength hS)

theorem repThickness_le [Finite N] [Finite M]
    {G : NullableBinaryCFG N A} {s : FreeMonoid A →* M}
    (hS : WordSubst G.lang s) {T : ℕ}
    (h : ∀ X, ∃ w, G.IsRepresentative s X w ∧ w.length ≤ T) :
    repThickness hS ≤ T := by
  apply Finset.sup_le
  intro X _
  obtain ⟨w, hw, hl⟩ := h X
  exact (repLength_min hS hw).trans hl

noncomputable def shortestRepresentatives [Finite N] [Finite M]
    {G : NullableBinaryCFG N A} {s : FreeMonoid A →* M}
    (hS : WordSubst G.lang s) :
    Representatives (G.refinement s) s (repThickness hS) where
  word X := (repLength_spec hS X).choose
  bounded X := ((repLength_spec hS X).choose_spec.2).trans_le (Finset.le_sup (Finset.mem_univ X))
  type {X} p := (refinement_yield_type p).trans ((repLength_spec hS X).choose_spec.1.1).symm
  dist {X} p := by
    rw [refinement_lang]
    exact (repLength_spec hS X).choose_spec.1.2 p

/-- Theorem 3.3: the counts are those of the retained typed
refinement, and the size input is the longest *shortest*
representative, not a bound on the shortest genuine typed yield.
The theorem also handles an empty language, with empty evidence. -/
theorem characteristic_sample_word [Finite N] [Finite M] [Fintype A]
    (G : NullableBinaryCFG N A) (s : FreeMonoid A →* M) (hS : WordSubst G.lang s) :
    ∃ C, Characteristic s G.lang C ∧
      C.card ≤ (initialSet (G.refinement s)).card + Fintype.card (G.refinement s).Production ∧
      ∀ w ∈ C, datumCost w ≤
        (Fintype.card (G.TypedRetained s) + 1)*max 1 (repThickness hS) := by
  have hs : WordSubst (G.refinement s).lang s := by rwa [refinement_lang]
  obtain ⟨C, hC, hc, hcost⟩ :=
    characteristic_of_representatives (G.typed s).retained_productive
      (G.typed s).retained_trail hs (shortestRepresentatives hS)
  rw [refinement_lang] at hC
  exact ⟨C, hC, hc, hcost⟩

local instance {S : Type*} [Fintype S] : Fintype (WithOne S) :=
  inferInstanceAs (Fintype (Option S))

/-- Transport the (F) bound on representative lengths from the original
possibly-nullable binary CFG to the exact statistic in Theorem 3.3. -/
theorem polynomial_repThickness {A S : Type*} [Fintype A] [Semigroup S]
    [Fintype S] [DecidableEq S] [Nonempty S] (K : MinimalIdeal S)
    (t : PosWord A →ₙ* S) (onto : Function.Surjective t) (hF : FibreCondition K t) :
    ∃ c d : ℕ, ∀ {N : Type*} [Fintype N] (G : NullableBinaryCFG N A)
      (hS : PositiveWordSubst G.lang t) T, G.HasShort T →
      repThickness (wordSubst_extendTyping hS) ≤ c * (Fintype.card N + T + 2)^d := by
  obtain ⟨c, d, hbound⟩ := polynomial_representatives K t onto hF
  refine ⟨c, d, ?_⟩
  intro N _ G hS T hT
  apply repThickness_le
  intro X
  obtain ⟨q⟩ := (G.typed (extendTyping t)).retained_productive X
  obtain ⟨w, hw, htype, hdist⟩ :=
    hbound G hS T hT q.forgetRetained.eraseTypes X.property.2.eraseTypes
  have hval : ofList q.forgetRetained.eraseTypes.yield = ofList q.yield := by simp
  rw [hval] at htype hdist
  refine ⟨ofList w, ⟨htype.trans (refinement_yield_type q), fun p => ?_⟩, hw⟩
  have hd := X.property.2.same_distribution (wordSubst_extendTyping hS)
    p.forgetRetained q.forgetRetained
  simpa using (show WordDist G.lang (ofList p.yield) (ofList w) from
    (by simpa using hd : WordDist G.lang (ofList p.yield) (ofList q.yield)).trans hdist)

end P11.FixedTyping.NullableBinaryCFG
