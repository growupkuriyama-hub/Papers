import P11.CFGPureHeight

/-! Count minimal marked subtrees in shortest pure derivations.
The recurrence counts actual bottommost occurrences and never counts
an ancestor of one of those occurrences as an additional seed. -/

namespace P11.FixedTyping.BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X : N}

abbrev MarkTest (G : BinaryCFG N A) := {X : N} → Parse G X → Bool

namespace Parse

def seedCount (f : MarkTest G) : {X : N} → Parse G X → ℕ
  | _, p@(.leaf _) => if f p then 1 else 0
  | _, p@(.unit _ q) => max (if f p then 1 else 0) (seedCount f q)
  | _, p@(.fork _ q r) => max (if f p then 1 else 0) (seedCount f q + seedCount f r)

theorem seedCount_pos (f : MarkTest G) (p : Parse G X) (h : f p = true) : 0 < p.seedCount f := by
  cases p <;> simp [seedCount,h]

private theorem oneSide {y z c h H U : ℕ} (hy : y ≤ c*(h+2)*U) (hz : z ≤ U)
    (hc : 0 < c) (hh : h ≤ H) : y+z ≤ c*(H+1+2)*U := by
  have he : c*(h+2)*U ≤ c*(H+2)*U :=
    Nat.mul_le_mul_right U (Nat.mul_le_mul_left c (by omega))
  have hu : U ≤ c*U := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right U hc
  have hh' : H+1+2 = H+2+1 := by omega
  rw [hh', Nat.mul_add, Nat.mul_one, Nat.add_mul]
  exact Nat.add_le_add (hy.trans he) (hz.trans hu)

private theorem bothSides {y z c d h k H U : ℕ} (hy : y ≤ c*(h+2)*U)
    (hz : z ≤ d*(k+2)*U) (hh : h ≤ H) (hk : k ≤ H) :
    y+z ≤ (c+d)*(H+1+2)*U := by
  have hy' : c*(h+2)*U ≤ c*(H+1+2)*U :=
    Nat.mul_le_mul_right U (Nat.mul_le_mul_left c (by omega))
  have hz' : d*(k+2)*U ≤ d*(H+1+2)*U :=
    Nat.mul_le_mul_right U (Nat.mul_le_mul_left d (by omega))
  simpa only [Nat.add_mul] using Nat.add_le_add (hy.trans hy') (hz.trans hz')

/-- If every mark-free pure-best subtree has length at most U, then
j minimal marks force the length to be at most j(height+2)U.
At a minimal mark both children are mark-free, so no separate
length assumption on minimal marks is necessary. -/
theorem seedCount_density {a : A} (f : MarkTest G) {U : ℕ} (hU : 1 ≤ U)
    (hzero : ∀ {X : N} (p : Parse G X), p.PureBest a → p.seedCount f = 0 → p.yield.length ≤ U)
    (p : Parse G X) (hp : p.PureBest a) (hn : 0 < p.seedCount f) :
    p.yield.length ≤ p.seedCount f * (p.height+2)*U := by
  induction p with
  | @leaf X b h =>
    simp only [yield, List.length_singleton, seedCount, height] at *
    split at * <;> simp_all
    omega
  | @unit X Y h p ih =>
    let c : ParseContext G Y X := .unit h .hole
    have hbest := c.best_focus p hp
    change p.yield.length ≤ (Parse.unit h p).seedCount f * (p.height+1+2)*U
    by_cases h0 : p.seedCount f = 0
    · have hel := hzero p hbest h0
      have hb : U ≤ (Parse.unit h p).seedCount f * (p.height+1+2)*U := by
        have hg : 1 ≤ (Parse.unit h p).seedCount f * (p.height+1+2) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hn.ne' (by omega))
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right U hg
      exact hel.trans hb
    · have hl := ih hbest (Nat.pos_of_ne_zero h0)
      have hcount : p.seedCount f ≤ (Parse.unit h p).seedCount f := by
        simp only [seedCount]
        omega
      exact hl.trans (Nat.mul_le_mul_right U (Nat.mul_le_mul hcount (by omega)))
  | @fork X Y Z h p q ihp ihq =>
    let lp : ParseContext G Y X := .left h .hole q
    let rp : ParseContext G Z X := .right h p .hole
    have hpb := lp.best_focus p hp
    have hqb := rp.best_focus q hp
    simp only [yield, List.length_append, height]
    have hcount : p.seedCount f+q.seedCount f ≤ (Parse.fork h p q).seedCount f := by
      simp only [seedCount]
      omega
    have hmul {k : ℕ} (hk : k ≤ (Parse.fork h p q).seedCount f) :
        k*(max p.height q.height+1+2)*U ≤
          (Parse.fork h p q).seedCount f*(max p.height q.height+1+2)*U :=
      Nat.mul_le_mul_right U (Nat.mul_le_mul_right _ hk)
    by_cases hp0 : p.seedCount f = 0 <;> by_cases hq0 : q.seedCount f = 0
    · have hl := hzero p hpb hp0
      have hr := hzero q hqb hq0
      have hy : p.yield.length+q.yield.length ≤ 1*(max p.height q.height+1+2)*U := by
        have hm : 2*U ≤ (max p.height q.height+1+2)*U := Nat.mul_le_mul_right U (by omega)
        simp only [Nat.one_mul]
        exact (show p.yield.length+q.yield.length ≤ 2*U by omega).trans hm
      exact hy.trans (hmul hn)
    · have hqpos := Nat.pos_of_ne_zero hq0
      have hl := hzero p hpb hp0
      have hr := ihq hqb hqpos
      rw [Nat.add_comm]
      exact (oneSide hr hl hqpos (Nat.le_max_right ..)).trans (hmul (by omega))
    · have hppos := Nat.pos_of_ne_zero hp0
      have hl := ihp hpb hppos
      have hr := hzero q hqb hq0
      exact (oneSide hl hr hppos (Nat.le_max_left ..)).trans (hmul (by omega))
    · have hl := ihp hpb (Nat.pos_of_ne_zero hp0)
      have hr := ihq hqb (Nat.pos_of_ne_zero hq0)
      exact (bothSides hl hr (Nat.le_max_left ..) (Nat.le_max_right ..)).trans (hmul hcount)

/-- Mark exactly when a subtree contains q minimal marks from the
previous layer. The count is defined on the same parse in both layers. -/
def nextLayer (f : MarkTest G) (q : ℕ) : MarkTest G :=
  fun p => decide (q ≤ p.seedCount f)

theorem no_next_layer_bound [Fintype N] {a : A} (f : MarkTest G) {q U : ℕ}
    (hq : 1 ≤ q) (hU : 1 ≤ U)
    (hzero : ∀ {X : N} (p : Parse G X), p.PureBest a → p.seedCount f = 0 → p.yield.length ≤ U)
    (p : Parse G X) (hp : p.PureBest a) (hz : p.seedCount (nextLayer f q) = 0) :
    p.yield.length ≤ q*(Fintype.card N+2)*U := by
  have hcount : p.seedCount f < q := by
    by_contra he
    have hflag : nextLayer f q p = true := decide_eq_true (Nat.le_of_not_gt he)
    have hpos := seedCount_pos _ p hflag
    omega
  by_cases hp0 : p.seedCount f = 0
  · have hl := hzero p hp hp0
    have hmul : 1 ≤ q*(Fintype.card N+2) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hu := Nat.mul_le_mul_right U hmul
    exact hl.trans (by simpa only [Nat.one_mul] using hu)
  · have hl := seedCount_density f hU hzero p hp (Nat.pos_of_ne_zero hp0)
    have hh := hp.height_le_card
    exact hl.trans (Nat.mul_le_mul_right U
      (Nat.mul_le_mul (Nat.le_of_lt hcount) (by omega)))

def baseLayer (T : ℕ) : MarkTest G := fun p => decide (T < p.yield.length)

theorem no_base_layer_bound (T : ℕ) (p : Parse G X)
    (h : p.seedCount (baseLayer T) = 0) : p.yield.length ≤ T := by
  by_contra he
  have hflag : baseLayer T p = true := decide_eq_true (Nat.lt_of_not_ge he)
  have hl := seedCount_pos _ p hflag
  omega

/-- The two nested no-mark thresholds used for macro- and super-seeds.
This proves the length estimates, not the existence of the particular
sentinel word replacing a macro- or super-seed. -/
theorem no_super_layer_bound [Fintype N] {a : A} {T q r : ℕ}
    (hT : 1 ≤ T) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (p : Parse G X) (hp : p.PureBest a)
    (h : p.seedCount (nextLayer (nextLayer (baseLayer T) q) r) = 0) :
    p.yield.length ≤ r*(Fintype.card N+2)*(q*(Fintype.card N+2)*T) := by
  have hU : 1 ≤ q*(Fintype.card N+2)*T :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
      (Nat.mul_ne_zero (by omega) (by omega)) (by omega))
  apply no_next_layer_bound _ hr hU _ p hp h
  intro Y y hy hz
  exact no_next_layer_bound _ hq hT (fun x _ hx => no_base_layer_bound T x hx) y hy hz

end Parse

end P11.FixedTyping.BinaryCFG
