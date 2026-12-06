import P10.Filter

namespace P10

-- Algebraic part of rooting, after syntactic factorization at the LCA.
structure RelativeConjunction {A : Type} (g : A → A → A)
    (S R : A → Prop) : Prop where
  nonempty : ∃ p, R p
  subset : ∀ p, R p → S p
  proper : ∃ p, S p ∧ ¬ R p
  closed : ∀ x y, S x → S y → S (g x y)
  iff_both : ∀ x y, S x → S y → (R (g x y) ↔ R x ∧ R y)

def pairImage (a : A → A → A) (S : A → Prop) (p : A) : Prop :=
  ∃ x y, S x ∧ S y ∧ a x y = p

theorem relative_conjunction_root_algebra {A : Type}
    (a : A → A → A) (c : A → A) (S R : A → Prop)
    (h : RelativeConjunction (fun x y => c (a x y)) S R) :
    RelativeConjunction (fun p q => a (c p) (c q)) (pairImage a S)
      (fun p => pairImage a S p ∧ R (c p)) := by
  have hc : ∀ p, pairImage a S p → S (c p) := by
    rintro p ⟨x, y, hx, hy, rfl⟩
    exact h.closed x y hx hy
  have hclosed : ∀ x y, pairImage a S x → pairImage a S y →
      pairImage a S (a (c x) (c y)) :=
    fun x y hx hy => ⟨c x, c y, hc x hx, hc y hy, rfl⟩
  refine ⟨?_, fun _ hp => hp.1, ?_, hclosed, ?_⟩
  · obtain ⟨r, hr⟩ := h.nonempty
    have hrs := h.subset r hr
    exact ⟨a r r, ⟨r, r, hrs, hrs, rfl⟩, (h.iff_both r r hrs hrs).mpr ⟨hr, hr⟩⟩
  · obtain ⟨s, hs, hn⟩ := h.proper
    exact ⟨a s s, ⟨s, s, hs, hs, rfl⟩,
      fun hp => hn ((h.iff_both s s hs hs).mp hp.2).1⟩
  · intro x y hx hy
    constructor
    · intro hp
      obtain ⟨hxr, hyr⟩ := (h.iff_both (c x) (c y) (hc x hx) (hc y hy)).mp hp.2
      exact ⟨⟨hx, hxr⟩, ⟨hy, hyr⟩⟩
    · intro hp
      exact ⟨hclosed x y hx hy,
        (h.iff_both (c x) (c y) (hc x hx) (hc y hy)).mpr ⟨hp.1.2, hp.2.2⟩⟩

end P10
