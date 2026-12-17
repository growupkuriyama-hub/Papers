import P11.WordLearnerEvidence
import P11.NullableCFGTable

/-! Quantitative accounting for typing and pruning. A production can
be recovered from its original rule and the types of at most two
children; the parent type is not an extra degree of freedom. -/
namespace P11.FixedTyping.NullableBinaryCFG

open FreeMonoid

variable {N A M : Type*} [Monoid M] {G : NullableBinaryCFG N A} {s : FreeMonoid A →* M}

def RuleIndex.mapLabels {N' : Type*} (f : N → N') : RuleIndex N A → RuleIndex N' A
  | .inl X => .inl (f X)
  | .inr (.inl (X,a)) => .inr (.inl (f X,a))
  | .inr (.inr (.inl (X,Y))) => .inr (.inr (.inl (f X,f Y)))
  | .inr (.inr (.inr (X,Y,Z))) => .inr (.inr (.inr (f X,f Y,f Z)))

theorem RuleIndex.mapLabels_injective {N' : Type*} {f : N → N'} (hf : Function.Injective f) :
    Function.Injective (RuleIndex.mapLabels (A := A) f) := by
  rintro (X | ⟨X,a⟩ | ⟨X,Y⟩ | ⟨X,Y,Z⟩) (X' | ⟨X',a'⟩ | ⟨X',Y'⟩ | ⟨X',Y',Z'⟩)
  all_goals simp only [RuleIndex.mapLabels, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, Prod.mk.injEq]; try tauto

def Production.forgetPruning (r : G.retained.Production) : G.Production :=
  ⟨r.val.mapLabels Subtype.val, by
    obtain ⟨r, hr⟩ := r
    rcases r with X | ⟨X,a⟩ | ⟨X,Y⟩ | ⟨X,Y,Z⟩ <;> exact hr⟩

theorem Production.forgetPruning_injective :
    Function.Injective (Production.forgetPruning (G := G)) := by
  intro a b h
  exact Subtype.ext (RuleIndex.mapLabels_injective Subtype.val_injective (congrArg Subtype.val h))

def Production.withChildTypes (r : (G.typed s).Production) : G.Production × (M × M) :=
  match r with
  | ⟨.inl X, h⟩ => (⟨.inl X.1, h.1⟩, (1, 1))
  | ⟨.inr (.inl (X,a)), h⟩ => (⟨.inr (.inl (X.1,a)), h.1⟩, (1, 1))
  | ⟨.inr (.inr (.inl (X,Y))), h⟩ => (⟨.inr (.inr (.inl (X.1,Y.1))), h.1⟩, (Y.2, 1))
  | ⟨.inr (.inr (.inr (X,Y,Z))), h⟩ =>
      (⟨.inr (.inr (.inr (X.1,Y.1,Z.1))), h.1⟩, (Y.2, Z.2))

theorem Production.withChildTypes_injective :
    Function.Injective (Production.withChildTypes (G := G) (s := s)) := by
  rintro ⟨r, hr⟩ ⟨q, hq⟩ he
  have h := congrArg (fun x : G.Production × (M × M) => (x.1.val, x.2)) he
  clear he
  apply Subtype.ext
  rcases r with ⟨X,p⟩ | ⟨⟨X,p⟩,a⟩ | ⟨⟨X,p⟩,⟨Y,t⟩⟩ | ⟨⟨X,p⟩,⟨Y,t⟩,⟨Z,u⟩⟩ <;>
  rcases q with ⟨X',p'⟩ | ⟨⟨X',p'⟩,a'⟩ | ⟨⟨X',p'⟩,⟨Y',t'⟩⟩ | ⟨⟨X',p'⟩,⟨Y',t'⟩,⟨Z',u'⟩⟩ <;>
  simp only [withChildTypes, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    Prod.mk.injEq, true_and, and_true, false_and] at h ⊢
  all_goals
    simp only [RuleIndex.valid, typed] at hr hq
    aesop

theorem refinement_rule_count [Fintype N] [Fintype A] [Fintype M] :
    Fintype.card (G.refinement s).Production ≤ Fintype.card G.Production * (Fintype.card M)^2 := by
  have hc := Fintype.card_le_of_injective _
    ((Production.withChildTypes_injective (s := s) (G := G)).comp
      (Production.forgetPruning_injective (G := G.typed s)))
  simpa only [Fintype.card_prod, pow_two] using hc

theorem refinement_label_count [Fintype N] [Fintype M] :
    Fintype.card (G.TypedRetained s) ≤ Fintype.card N * Fintype.card M := by
  let f : G.TypedRetained s → N × M := Subtype.val
  simpa only [Fintype.card_prod] using (Fintype.card_le_of_injective f Subtype.val_injective)
private def Parse.rootRule {X : N} (p : G.Parse X) : G.Production :=
  match p with
  | .empty h => ⟨.inl X, h⟩
  | .leaf (a := a) h => ⟨.inr (.inl (X,a)), h⟩
  | .unit (Y := Y) h _ => ⟨.inr (.inr (.inl (X,Y))), h⟩
  | .fork (Y := Y) (Z := Z) h _ _ => ⟨.inr (.inr (.inr (X,Y,Z))), h⟩

theorem label_count_of_productive [Fintype N] [Fintype A]
    (hP : ∀ X, Nonempty (G.Parse X)) : Fintype.card N ≤ Fintype.card G.Production :=
  Fintype.card_le_of_surjective Production.head (fun X => by
    obtain ⟨p⟩ := hP X
    exact ⟨p.rootRule, by cases p <;> rfl⟩)

theorem RuleTable.rule_count [Fintype N] [Fintype A] (R : RuleTable N A) :
    Fintype.card R.raw.Production ≤ R.presentationSize := by
  classical
  let f (r : R.raw.Production) :
      (↥R.empty ⊕ (↥R.letter ⊕ (↥R.unit ⊕ ↥R.pair))) :=
    match r with
    | ⟨.inl X, h⟩ => .inl ⟨X,h⟩
    | ⟨.inr (.inl (X,a)), h⟩ => .inr (.inl ⟨(X,a),h⟩)
    | ⟨.inr (.inr (.inl (X,Y))), h⟩ => .inr (.inr (.inl ⟨(X,Y),h⟩))
    | ⟨.inr (.inr (.inr (X,Y,Z))), h⟩ => .inr (.inr (.inr ⟨(X,Y,Z),h⟩))
  let g : (↥R.empty ⊕ (↥R.letter ⊕ (↥R.unit ⊕ ↥R.pair))) → RuleIndex N A
    | .inl X => .inl X.val
    | .inr (.inl a) => .inr (.inl a.val)
    | .inr (.inr (.inl r)) => .inr (.inr (.inl r.val))
    | .inr (.inr (.inr r)) => .inr (.inr (.inr r.val))
  have hin : Function.Injective f := by
    intro r q he
    apply Subtype.ext
    have h (p : R.raw.Production) : g (f p) = p.val := by
      obtain ⟨r, hr⟩ := p
      rcases r with X | ⟨X,a⟩ | ⟨X,Y⟩ | ⟨X,Y,Z⟩ <;> rfl
    rw [← h r, ← h q, he]
  have hc := Fintype.card_le_of_injective f hin
  simp only [Fintype.card_sum, Fintype.card_coe] at hc
  unfold RuleTable.presentationSize
  omega

end P11.FixedTyping.NullableBinaryCFG
