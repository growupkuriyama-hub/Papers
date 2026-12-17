import P11.CFGManySentinels
import P11.GuardedCriterion

namespace P11.FixedTyping.BinaryCFG

open FreeMonoid

variable {N A S : Type*} {G : BinaryCFG N A} {X Y : N}
variable [Fintype N] [DecidableEq N] [Semigroup S] [Finite S]

/-- The isolated-letter corollary. An empty mixed fibre (including
a one-letter alphabet) gives a vacuous guarded hypothesis. -/
theorem isolated_representative
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s) (hsub : PositiveWordSubst G.lang s)
    {a : A} (hfibre : ∀ w : PosWord A, s w=s (letter a) ↔ AllA a w.val.toList)
    {k : S} (hmixed : ∀ w : PosWord A, a ∈ w.val.toList →
      (∃ b ∈ w.val.toList, b ≠ a) → s w=k)
    {T : ℕ} (hT : 1≤T) (hshort : HasShort G T)
    {r : ℕ} (hr : 0<r)
    (hi : ∀ x : S, (↑x : WithOne S)^r*(↑x : WithOne S)^r=(↑x : WithOne S)^r)
    (c : ParseContext G X Y) (hy : Y ∈ G.initial)
    (p : Parse G X) (hp : p.Pure a) :
    ∃ j, 0<j ∧ j≤manySentinelCost (Nat.card S) r 1 (Fintype.card N) T ∧
      extendTyping s ((FreeMonoid.of a)^j) = (s (letter a) : WithOne S) ∧
      ∀ t : Parse G X, t.Pure a → WordDist G.lang (ofList t.yield) ((FreeMonoid.of a)^j) := by
  letI : Nonempty S := ⟨k⟩
  obtain ⟨K⟩ := MinimalIdeal.exists_of_finite (S:=S)
  have he : s (letter a)*s (letter a)=s (letter a) := by
    rw [← map_mul]
    apply (hfibre _).mpr
    change AllA a [a,a]
    intro b hb
    simpa using hb
  have guard : GuardHypothesis (extendTyping s) K a 1 := by
    intro w _ _ hg
    cases hg with
    | suc pre mid tail hx _ =>
      obtain ⟨b,hb,hba⟩ := hx
      let u := pre++[a]++mid++[a]++tail
      have ha : a ∈ u := by simp [u]
      have hm : b ∈ u := by simp [u,hb]
      have hu : ofList u ≠ 1 := by
        intro h
        have h' := congrArg FreeMonoid.toList h
        change u=[] at h'
        rw [h'] at ha
        exact List.not_mem_nil ha
      let v : PosWord A := ⟨ofList u,hu⟩
      have hval := hmixed v ha ⟨b,hm,hba⟩
      exact ⟨k,(isolated_mixed_mem_minimal s onto K hba hmixed).2,by
        change extendTyping s v.val = _
        rw [extendTyping_pos,hval]⟩
  exact many_sentinels hsub K (extendTyping_pos s (letter a)) he hT hshort guard hr hi c hy p hp

end P11.FixedTyping.BinaryCFG
