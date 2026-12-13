import P11.CFGMinimalSeeds

/-! For the first layer, an ordinary short replacement is guaranteed
to be genuinely nonpure; this is not inferred from a type test. -/

namespace P11.FixedTyping.BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X : N}

namespace Mark

theorem selected_before_best {p : Parse G X} (m : Mark G p) {a : A} (h : p.PureBest a) :
    ∀ s ∈ m.selected, s.2.before.PureBest a := by
  induction m with
  | atRoot p q =>
    intro s hs
    obtain rfl := List.mem_singleton.mp hs
    exact h
  | @unit X Y hu p _ ih =>
    let c : ParseContext G Y X := .unit hu .hole
    exact ih (c.best_focus p h)
  | @left X Y Z hb p q _ ih =>
    let c : ParseContext G Y X := .left hb .hole q
    exact ih (c.best_focus p h)
  | @right X Y Z hb p q _ ih =>
    let c : ParseContext G Z X := .right hb p .hole
    exact ih (c.best_focus q h)
  | @both X Y Z hb p q _ _ ihp ihq =>
    let l : ParseContext G Y X := .left hb .hole q
    let r : ParseContext G Z X := .right hb p .hole
    intro s hs
    exact (List.mem_append.mp hs).elim (ihp (l.best_focus p h) s) (ihq (r.best_focus q h) s)

end Mark

namespace Parse

theorem minimal_seed_length {a : A} (f : MarkTest G) {U : ℕ} (hU : 1 ≤ U)
    (hzero : ∀ {Y : N} (q : Parse G Y), q.PureBest a → q.seedCount f = 0 → q.yield.length ≤ U)
    (p : Parse G X) (hp : p.PureBest a) (h : p.belowCount f = 0) :
    p.yield.length ≤ 2*U := by
  cases p with
  | leaf => simp only [yield, List.length_singleton]; omega
  | @unit X Y hu p =>
    let c : ParseContext G Y X := .unit hu .hole
    have hl := hzero p (c.best_focus p hp) h
    simp only [yield]
    omega
  | @fork X Y Z hb p q =>
    let l : ParseContext G Y X := .left hb .hole q
    let r : ParseContext G Z X := .right hb p .hole
    simp only [belowCount] at h
    have hl := hzero p (l.best_focus p hp) (by omega)
    have hr := hzero q (r.best_focus q hp) (by omega)
    simp only [yield, List.length_append]
    omega

/-- Every actual base-seed occurrence has length in [2,2T] and
has a short alternative which contains a letter other than a. -/
theorem base_seed_alternative {a : A} {T : ℕ} (hT : 1 ≤ T)
    (short : ShortChoice G T) (p : Parse G X) (hp : p.PureBest a)
    (hmark : baseLayer T p = true) (hmin : p.belowCount (baseLayer T) = 0) :
    let q := (short p).val
    2 ≤ p.yield.length ∧ p.yield.length ≤ 2*T ∧ q.yield.length ≤ T ∧
      ∃ b ∈ q.yield, b ≠ a := by
  dsimp only
  have hl : T < p.yield.length := of_decide_eq_true hmark
  have hshort := (short p).property
  refine ⟨by omega, minimal_seed_length _ hT (fun q _ h => no_base_layer_bound T q h)
    p hp hmin, hshort,?_⟩
  classical
  by_contra H
  push_neg at H
  have hL := hp.shortest (short p).val H
  omega

end Parse

end P11.FixedTyping.BinaryCFG
