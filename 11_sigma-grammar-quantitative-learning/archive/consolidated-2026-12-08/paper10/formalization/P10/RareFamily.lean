import P10.TwoHoles
import P10.BigNodes

namespace P10
open scoped BigOperators

def Rooted2.shellNodes {S : Signature} (r : Rooted2 S) : Nat :=
  1 + (∑ i, if h : i = r.left then 0 else
    if k : i = r.right then 0 else (r.side i h k).nodes) +
    r.leftContext.nodes + r.rightContext.nodes

theorem Rooted2.nodes_fill {S : Signature} (r : Rooted2 S) (x y : Term S) :
    (r.fill x y).nodes = r.shellNodes + x.nodes + y.nodes := by
  rw [Rooted2.fill, Term.nodes_node]
  have hex :
      (fun i => (if h : i = r.left then r.leftContext.fill x
        else if k : i = r.right then r.rightContext.fill y else r.side i h k).nodes) =
      (fun i => ((if h : i = r.left then 0
        else if k : i = r.right then 0 else (r.side i h k).nodes) +
        (if i = r.left then (r.leftContext.fill x).nodes else 0)) +
        (if i = r.right then (r.rightContext.fill y).nodes else 0)) := by
    funext i
    by_cases h : i = r.left <;> by_cases k : i = r.right <;>
      simp [h,k,r.distinct,Ne.symm r.distinct] at *
  rw [hex, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ r.left),
    if_pos (Finset.mem_univ r.right), Context.nodes_fill, Context.nodes_fill, shellNodes]
  omega

def Rooted2.spoiler {S : Signature} (r : Rooted2 S) (good bad t : Term S) : Term S :=
  r.fill good (r.fill t bad)

def Rooted2.level {S : Signature} (r : Rooted2 S) (seed good bad : Term S) :
    Nat → Term S → Prop
  | 0, t => t = seed
  | n+1, t =>
    (∃ u v, r.level seed good bad n u ∧ r.level seed good bad n v ∧
      t = r.fill u v) ∨
    (∃ u, r.level seed good bad n u ∧ t = r.spoiler good bad u)

def Rooted2.rare {S : Signature} (r : Rooted2 S) (seed : Term S) : Nat → Term S
  | 0 => seed
  | n+1 => r.fill (r.rare seed n) (r.rare seed n)

def Rooted2.thin {S : Signature} (r : Rooted2 S) (seed good bad : Term S) :
    Nat → Term S
  | 0 => seed
  | n+1 => r.spoiler good bad (r.thin seed good bad n)

theorem Rooted2.rare_mem {S : Signature} (r : Rooted2 S) (seed good bad : Term S) (n : Nat) :
    r.level seed good bad n (r.rare seed n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact .inl ⟨_,_,ih,ih,rfl⟩

theorem Rooted2.thin_mem {S : Signature} (r : Rooted2 S) (seed good bad : Term S) (n : Nat) :
    r.level seed good bad n (r.thin seed good bad n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact .inr ⟨_,ih,rfl⟩

theorem Rooted2.rare_nodes {S : Signature} (r : Rooted2 S) (seed : Term S) (n : Nat) :
    2^n ≤ (r.rare seed n).nodes := by
  induction n with
  | zero => exact seed.nodes_pos
  | succ n ih =>
    rw [rare, r.nodes_fill, Nat.pow_succ]
    omega

theorem Rooted2.thin_nodes {S : Signature} (r : Rooted2 S) (seed good bad : Term S) (n : Nat) :
    (r.thin seed good bad n).nodes =
      seed.nodes + n*(2*r.shellNodes + good.nodes + bad.nodes) := by
  induction n with
  | zero => simp [thin]
  | succ n ih =>
    rw [thin, spoiler, r.nodes_fill, r.nodes_fill, ih, Nat.succ_mul n]
    omega

theorem Rooted2.level_closed {S : Signature} {A : Type} (r : Rooted2 S)
    (a : Algebra S A) {S₀ R : A → Prop} (hr : RelativeConjunction (r.eval a) S₀ R)
    {seed good bad : Term S} (hs : S₀ (seed.eval a)) (hg : S₀ (good.eval a))
    (hb : S₀ (bad.eval a)) :
    ∀ n t, r.level seed good bad n t → S₀ (t.eval a) := by
  intro n
  induction n with
  | zero => intro t ht; exact ht.symm ▸ hs
  | succ n ih =>
    intro t ht
    rcases ht with ⟨u,v,hu,hv,rfl⟩ | ⟨u,hu,rfl⟩
    · rw [r.eval_fill]
      exact hr.closed _ _ (ih _ hu) (ih _ hv)
    · rw [spoiler, r.eval_fill, r.eval_fill]
      exact hr.closed _ _ hg (hr.closed _ _ (ih _ hu) hb)

theorem Rooted2.spoiler_not_rare {S : Signature} {A : Type} (r : Rooted2 S)
    (a : Algebra S A) {S₀ R : A → Prop} (hr : RelativeConjunction (r.eval a) S₀ R)
    {good bad t : Term S} (hg : S₀ (good.eval a)) (hb : S₀ (bad.eval a))
    (hbn : ¬ R (bad.eval a)) (ht : S₀ (t.eval a)) :
    ¬ R ((r.spoiler good bad t).eval a) := by
  rw [spoiler, r.eval_fill, r.eval_fill]
  intro hp
  have hi := ((hr.iff_both _ _ hg (hr.closed _ _ ht hb)).mp hp).2
  exact hbn ((hr.iff_both _ _ ht hb).mp hi).2

theorem Rooted2.rare_type {S : Signature} {A : Type} (r : Rooted2 S)
    (a : Algebra S A) {S₀ R : A → Prop} (hr : RelativeConjunction (r.eval a) S₀ R)
    {seed : Term S} (hs : R (seed.eval a)) (n : Nat) :
    R ((r.rare seed n).eval a) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [rare, r.eval_fill]
    exact (hr.iff_both _ _ (hr.subset _ ih) (hr.subset _ ih)).mpr ⟨ih,ih⟩

theorem Rooted2.rare_unique {S : Signature} {A : Type} (r : Rooted2 S)
    (a : Algebra S A) {S₀ R : A → Prop} (hr : RelativeConjunction (r.eval a) S₀ R)
    {seed good bad : Term S} (hs : R (seed.eval a)) (hg : S₀ (good.eval a))
    (hb : S₀ (bad.eval a)) (hbn : ¬ R (bad.eval a)) :
    ∀ n t, r.level seed good bad n t → (R (t.eval a) ↔ t = r.rare seed n) := by
  have hc := r.level_closed a hr (hr.subset _ hs) hg hb
  intro n
  induction n with
  | zero => intro t ht; cases ht; simp [rare,hs]
  | succ n ih =>
    intro t ht
    refine ⟨?_, fun he => he.symm ▸ r.rare_type a hr hs (n+1)⟩
    rcases ht with ⟨u,v,hu,hv,rfl⟩ | ⟨u,hu,rfl⟩
    · rw [r.eval_fill]
      intro h
      obtain ⟨hr₁,hr₂⟩ := (hr.iff_both _ _ (hc _ _ hu) (hc _ _ hv)).mp h
      rw [(ih _ hu).mp hr₁, (ih _ hv).mp hr₂, rare]
    · intro h
      exact False.elim (r.spoiler_not_rare a hr hg hb hbn (hc _ _ hu) h)

end P10
