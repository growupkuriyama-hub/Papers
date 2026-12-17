import P11.WordRepresentativeEvidence
import P11.TextLearner

/-! Specialize the first-repeat learner to the actual word
reconstruction. Correct membership is a separate interface;
no running-time theorem is claimed in this file. -/

namespace P11.FixedTyping.DirectWordRec

open FreeMonoid NullableBinaryCFG

variable {N A M : Type*} [Monoid M] {s : FreeMonoid A →* M}

theorem empty_lang : (grammar s (∅ : Set (FreeMonoid A))).lang = ∅ := by
  refine Set.Subset.antisymm ?_ (Set.empty_subset _)
  rintro w ⟨q, ⟨x, hx, _⟩, _⟩
  exact hx

theorem characteristic_nonempty {L : Set (FreeMonoid A)} {C : Finset (FreeMonoid A)}
    (hL : L.Nonempty) (hC : Characteristic s L C) : C.Nonempty := by
  by_contra hc
  rw [Finset.not_nonempty_iff_eq_empty.mp hc] at hC
  have h := hC.2 ∅ Finset.Subset.rfl (by simp)
  rw [Finset.coe_empty, empty_lang] at h
  exact hL.ne_empty h.symm

section Machine
variable [DecidableEq (FreeMonoid A)]

def wordMachine (s : FreeMonoid A →* M) (accept : Finset (FreeMonoid A) → FreeMonoid A → Bool)
    (haccept : ∀ D w, accept D w = true ↔ w ∈ (grammar s (D : Set (FreeMonoid A))).lang) :
    TextLearner.Machine (FreeMonoid A) where
  lang D := (grammar s (D : Set (FreeMonoid A))).lang
  accepts := accept
  correct := haccept

theorem wordMachine_txtEx {L : Set (FreeMonoid A)} {C : Finset (FreeMonoid A)}
    (hs : WordSubst L s) (hC : Characteristic s L C)
    {accept : Finset (FreeMonoid A) → FreeMonoid A → Bool}
    (haccept : ∀ D w, accept D w = true ↔ w ∈ (grammar s (D : Set (FreeMonoid A))).lang) :
    TxtExOn (wordMachine s accept haccept).hyp (wordMachine s accept haccept).lang L :=
  (wordMachine s accept haccept).txtEx hC (fun _ _ => coverage)
    (fun _ hD => soundness hD hs)

theorem wordMachine_cheapest_lock {L : Set (FreeMonoid A)} {C : Finset (FreeMonoid A)}
    (hL : L.Nonempty) (hC : Characteristic s L C)
    {accept : Finset (FreeMonoid A) → FreeMonoid A → Bool}
    (haccept : ∀ D w, accept D w = true ↔ w ∈ (grammar s (D : Set (FreeMonoid A))).lang) :
    ∃ a ∈ C, (∀ w ∈ C, datumCost a ≤ datumCost w) ∧
      ∃ σ, SemanticLock (wordMachine s accept haccept).hyp (wordMachine s accept haccept).lang L σ ∧
        (σ.map datumCost).sum = (∑ w ∈ C, datumCost w) + datumCost a :=
  (wordMachine s accept haccept).locking_min_cost hC (characteristic_nonempty hL hC) datumCost

theorem wordMachine_evidence [Finite N] [Finite M] [Fintype A]
    (G : NullableBinaryCFG N A) (hL : G.lang.Nonempty) (hS : WordSubst G.lang s)
    {accept : Finset (FreeMonoid A) → FreeMonoid A → Bool}
    (haccept : ∀ D w, accept D w = true ↔ w ∈ (grammar s (D : Set (FreeMonoid A))).lang) :
    let Cmax := (initialSet (G.refinement s)).card + Fintype.card (G.refinement s).Production
    let Wmax := (Fintype.card (G.TypedRetained s) + 1)*max 1 (repThickness hS)
    ∃ C σ, Characteristic s G.lang C ∧
      SemanticLock (wordMachine s accept haccept).hyp (wordMachine s accept haccept).lang G.lang σ ∧
      (∑ w ∈ C, datumCost w) ≤ Cmax*Wmax ∧ (σ.map datumCost).sum ≤ (Cmax+1)*Wmax := by
  dsimp
  obtain ⟨C, hC, hcard, hw⟩ := characteristic_sample_word G s hS
  obtain ⟨a, ha, _, σ, hσ, hcost⟩ := wordMachine_cheapest_lock hL hC haccept
  let W := (Fintype.card (G.TypedRetained s)+1)*max 1 (repThickness hS)
  have hsum : (∑ w ∈ C, datumCost w) ≤
      ((initialSet (G.refinement s)).card + Fintype.card (G.refinement s).Production)*W := by
    calc
      _ ≤ ∑ _x ∈ C, W := Finset.sum_le_sum (fun x hx => hw x hx)
      _ = C.card*W := by simp
      _ ≤ _ := Nat.mul_le_mul_right W hcard
  refine ⟨C, σ, hC, hσ, hsum, ?_⟩
  rw [hcost, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add hsum (hw a ha)

end Machine
end P11.FixedTyping.DirectWordRec
