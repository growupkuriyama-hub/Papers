import P11.Pruning
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

namespace P11.Grammar
universe u v w n
variable {S : Type u} {O : S → Type v} {B : S → Type w}
variable {h : (i : S) → O i → B i} {obs : S} {N : S → Type n}
variable {G : Grammar h N obs}

def eraseRule (keep : Sigma N → Prop) (q : Rule h (Keep keep)) : Rule h N :=
  ⟨q.op, q.lhs.val, fun j => (q.rhs j).val⟩

theorem eraseRule_injective (keep : Sigma N → Prop) :
    Function.Injective (eraseRule (h := h) keep) := by
  rintro ⟨f, X, xs⟩ ⟨g, Y, ys⟩ eq
  obtain ⟨hfg, hXY, hxy⟩ := Rule.mk.inj eq
  change f = g at hfg
  subst g
  have e₁ : X = Y := Subtype.ext (eq_of_heq hXY)
  have e₂ : xs = ys := funext (fun j => Subtype.ext (congrFun (eq_of_heq hxy) j))
  rw [e₁, e₂]

theorem restrict_rule_card_le (keep : Sigma N → Prop) (hg : G.rules.Finite) :
    (restrict_rules_finite (keep := keep) hg).toFinset.card ≤ hg.toFinset.card := by
  classical
  rw [← Finset.card_image_of_injective _ (eraseRule_injective (h := h) keep)]
  apply Finset.card_le_card
  intro r hr
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨r, hrr, hl, hs, he⟩ := (Set.Finite.mem_toFinset _).mp hq
  rw [he]
  exact hg.mem_toFinset.mpr hrr

section RankZero
variable {O₀ : Unit → Type v} {B₀ : Unit → Type w} {N₀ : Unit → Type n}
variable {h₀ : (i : Unit) → O₀ i → B₀ i} (G₀ : Grammar h₀ N₀ ())
variable [∀ i, Fintype (N₀ i)] [∀ i, Fintype (B₀ i)]

theorem ready_nonterm_card_le :
    letI := G₀.readyFintype
    Fintype.card (Sigma G₀.ReadyN) ≤ Fintype.card (N₀ ()) * Fintype.card (B₀ ()) := by
  letI := G₀.readyFintype
  let f : Sigma G₀.ReadyN → N₀ () × B₀ () := fun ⟨⟨⟩, a⟩ => a.val.val
  have hf : Function.Injective f := by
    rintro ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩ eq
    have e : a = b := Subtype.ext (Subtype.ext eq)
    rw [e]
  exact (Fintype.card_le_of_injective f hf).trans_eq (Fintype.card_prod _ _)

theorem raw_rule_card_le (hg : G₀.rules.Finite) {b : Nat}
    (arity : ∀ r ∈ G₀.rules, r.op.arity ≤ b) (states : Nonempty (B₀ ())) :
    ((G₀.finite_refine hg (Set.toFinite G₀.initial) Set.univ).1).toFinset.card ≤
      hg.toFinset.card * Fintype.card (B₀ ()) ^ b := by
  classical
  let src := hg.toFinset.attach
  let fiber := fun r : {r // r ∈ hg.toFinset} =>
    ((Finset.univ : Finset ((j : Fin r.val.op.arity) → B₀ (r.val.op.arg j))))
  let lift : (Sigma fun r : {r // r ∈ hg.toFinset} =>
      (j : Fin r.val.op.arity) → B₀ (r.val.op.arg j)) → Rule h₀ (fun i => N₀ i × B₀ i) :=
    fun x => liftRule x.fst.val x.snd
  have inc : ((G₀.finite_refine hg (Set.toFinite G₀.initial) Set.univ).1).toFinset ⊆
      (src.sigma fiber).image lift := by
    intro q hq
    obtain ⟨r, hr, p, rfl⟩ := (Set.Finite.mem_toFinset _).mp hq
    let x : {r // r ∈ hg.toFinset} := ⟨r, hg.mem_toFinset.mpr hr⟩
    exact Finset.mem_image.mpr ⟨⟨x,p⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, rfl⟩
  refine (Finset.card_le_card inc).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_sigma]
  calc
    _ ≤ ∑ _r ∈ src, Fintype.card (B₀ ()) ^ b := by
      apply Finset.sum_le_sum
      intro r _
      have hs : ∀ j : Fin r.val.op.arity,
          Fintype.card (B₀ (r.val.op.arg j)) = Fintype.card (B₀ ()) := by
        intro j
        cases r.val.op.arg j
        rfl
      simp only [fiber, Finset.card_univ, Fintype.card_pi, hs, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      exact Nat.pow_le_pow_right (Fintype.card_pos_iff.mpr states)
        (arity r.val (hg.mem_toFinset.mp r.property))
    _ = _ := by simp [src]

theorem ready_rule_card_le (hg : G₀.rules.Finite) {b : Nat}
    (arity : ∀ r ∈ G₀.rules, r.op.arity ≤ b) (states : Nonempty (B₀ ())) :
    (G₀.ready_rules_finite hg).toFinset.card ≤
      hg.toFinset.card * Fintype.card (B₀ ()) ^ b := by
  have hraw := (G₀.finite_refine hg (Set.toFinite G₀.initial) Set.univ).1
  have hp := restrict_rules_finite (keep := G₀.rawRefined.Productive) hraw
  exact (restrict_rule_card_le G₀.productives.Reachable hp).trans <|
    (restrict_rule_card_le G₀.rawRefined.Productive hraw).trans (G₀.raw_rule_card_le hg arity states)

end RankZero
end P11.Grammar
