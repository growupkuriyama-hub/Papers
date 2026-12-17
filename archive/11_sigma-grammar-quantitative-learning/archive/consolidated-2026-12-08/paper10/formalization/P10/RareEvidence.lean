import P10.RareFamily
import P10.SingleTree

namespace P10

theorem Rooted2.level_deleted_is_filter {S : Signature} {A : Type} (r : Rooted2 S)
    (a : Algebra S A) {S₀ R : A → Prop} (hr : RelativeConjunction (r.eval a) S₀ R)
    {seed good bad : Term S} (hs : R (seed.eval a)) (hg : S₀ (good.eval a))
    (hb : S₀ (bad.eval a)) (hbn : ¬ R (bad.eval a)) (n : Nat) :
    (r.level seed good bad n : Set (Term S)) \ ({r.rare seed n} : Set (Term S)) =
      TypeFilter a (fun x => ¬ R x) (r.level seed good bad n) := by
  funext t
  apply propext
  constructor
  · rintro ⟨hm,hneq⟩
    exact ⟨hm, fun hr' => hneq (Set.mem_singleton_iff.mpr
      ((r.rare_unique a hr hs hg hb hbn n t hm).mp hr'))⟩
  · rintro ⟨hm,hnr⟩
    exact ⟨hm, fun he => hnr ((r.rare_unique a hr hs hg hb hbn n t hm).mpr
      (Set.mem_singleton_iff.mp he))⟩

theorem Rooted2.level_deleted_nonempty {S : Signature} {A : Type} (r : Rooted2 S)
    (a : Algebra S A) {S₀ R : A → Prop} (hr : RelativeConjunction (r.eval a) S₀ R)
    {seed good bad : Term S} (hs : R (seed.eval a)) (hg : S₀ (good.eval a))
    (hb : S₀ (bad.eval a)) (hbn : ¬ R (bad.eval a)) (n : Nat) :
    Set.Nonempty ((r.level seed good bad (n+1) : Set (Term S)) \ ({r.rare seed (n+1)} : Set (Term S))) := by
  rw [r.level_deleted_is_filter a hr hs hg hb hbn]
  refine ⟨r.thin seed good bad (n+1), r.thin_mem seed good bad (n+1), ?_⟩
  exact r.spoiler_not_rare a hr hg hb hbn
    (r.level_closed a hr (hr.subset _ hs) hg hb n _ (r.thin_mem seed good bad n))

theorem Rooted2.level_deleted_regular_substitutable {S : Signature} {A : Type}
    [Fintype A] (r : Rooted2 S) (a : Algebra S A) {S₀ R : A → Prop}
    (hr : RelativeConjunction (r.eval a) S₀ R)
    {seed good bad : Term S} (hs : R (seed.eval a)) (hg : S₀ (good.eval a))
    (hb : S₀ (bad.eval a)) (hbn : ¬ R (bad.eval a)) (n : Nat)
    (hreg : Regular (r.level seed good bad n))
    (hsub : HSubstitutable a (r.level seed good bad n)) :
    let L' := (r.level seed good bad n : Set (Term S)) \ ({r.rare seed n} : Set (Term S))
    Regular L' ∧ HSubstitutable a L' := by
  dsimp only
  rw [r.level_deleted_is_filter a hr hs hg hb hbn]
  exact singleTree_filter a hreg hsub (fun x => ¬ R x)

theorem Rooted2.level_sample_contains_large_tree {S : Signature} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat)
    {hyp : Set (Term S) → H} {language : H → Language (Term S)} {K J : Set (Term S)}
    (hK : CharSample hyp language (r.level seed good bad n) K)
    (hJ : CharSample hyp language ((r.level seed good bad n : Set (Term S)) \ ({r.rare seed n} : Set (Term S))) J) :
    ∃ t ∈ K, 2^n ≤ t.nodes :=
  ⟨r.rare seed n, singleTree_characteristic (r.rare_mem seed good bad n) hK hJ,
    r.rare_nodes seed n⟩

theorem Rooted2.level_lock_contains_large_tree {S : Signature} [Finite S.Symbol]
    {A : Type} (r : Rooted2 S) (a : Algebra S A) {S₀ R : A → Prop}
    (hr : RelativeConjunction (r.eval a) S₀ R)
    {seed good bad : Term S} (hs : R (seed.eval a)) (hg : S₀ (good.eval a))
    (hb : S₀ (bad.eval a)) (hbn : ¬ R (bad.eval a)) (n : Nat)
    {hyp : List (Term S) → H} {language : H → Language (Term S)} {s : List (Term S)}
    (hl : Locking hyp language (r.level seed good bad (n+1)) s)
    (hx : TxtExOn hyp language ((r.level seed good bad (n+1) : Set (Term S)) \ ({r.rare seed (n+1)} : Set (Term S)))) :
    ∃ t ∈ s, 2^(n+1) ≤ t.nodes :=
  ⟨r.rare seed (n+1), singleTree_locking (r.rare_mem seed good bad _) hl hx
    (r.level_deleted_nonempty a hr hs hg hb hbn n), r.rare_nodes seed (n+1)⟩

end P10
