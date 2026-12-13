import P11.MinimumFrontier

/-! The noncommutative shortening certificate bounds the number of
long subtrees per depth in a shortest typed derivation. -/

namespace P11.FixedTyping.BinaryCFG.LiteralExtension.Deriv

open FreeMonoid MinimumAnchorWords
open AlignedBlocks (liftedIdeal)
open scoped BigOperators

variable {N A S : Type*} [Semigroup S] {G : BinaryCFG N A} {R : Rules N A} {X : N}

def frontierCount {T : ℕ} (short : Short G R T) (p : Deriv G R X) (d : ℕ) : ℕ :=
  ((p.frontier short d).map Fragment.editable).sum

theorem best_frontier_valid (K : MinimalIdeal S) (s : FreeMonoid A →* WithOne S)
    {T : ℕ} (short : Short G R T)
    (hOut : ∀ {Y} (p : Deriv G R Y), p.Best s → T<p.yield.length → liftedIdeal K (p.eval s))
    (p : Deriv G R X) (hBest : p.Best s) (d : ℕ) :
    ∀ x ∈ p.frontier short d, x.valid K s := by
  have base {Y} (q : Deriv G R Y) (hb : q.Best s) : ∀ x ∈ q.frontier short 0,
      x.valid K s := by
    intro x hx
    simp only [frontier] at hx
    split at hx
    · rename_i he
      obtain rfl := List.mem_singleton.mp hx
      exact ⟨hOut q hb he,(short q).property.trans_lt he⟩
    · obtain rfl := List.mem_singleton.mp hx
      trivial
  induction p generalizing d with
  | leaf rule =>
    cases d with
    | zero => exact base (.leaf rule) hBest
    | succ k => intro x hx; obtain rfl := List.mem_singleton.mp hx; trivial
  | lit rule hn =>
    cases d with
    | zero => exact base (.lit rule hn) hBest
    | succ k => intro x hx; obtain rfl := List.mem_singleton.mp hx; trivial
  | unit rule p ih =>
    cases d with
    | zero => exact base (.unit rule p) hBest
    | succ k => exact ih ((Context.unit rule .hole).best_focus s p hBest) k
  | fork rule p q ihp ihq =>
    cases d with
    | zero => exact base (.fork rule p q) hBest
    | succ k =>
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact ihp ((Context.left rule .hole q).best_focus s p hBest) k x h
      · exact ihq ((Context.right rule p .hole).best_focus s q hBest) k x h

theorem best_width [Finite S] (K : MinimalIdeal S) (s : FreeMonoid A →* WithOne S)
    {T : ℕ} (short : Short G R T)
    (hOut : ∀ {Y} (q : Deriv G R Y), q.Best s → T<q.yield.length → liftedIdeal K (q.eval s))
    (p : Deriv G R X) (hBest : p.Best s) (d : ℕ) :
    p.frontierCount short d ≤ 2*(Nat.card K.carrier)^2 := by
  by_contra! h
  obtain ⟨ys,hy,hl,he⟩ := fragments_shorten K s (p.frontier short d)
    (p.best_frontier_valid K s short hOut hBest d) h
  obtain ⟨q,hq⟩ := p.frontier_replay short d hy
  rw [frontier_old] at hl he
  have hw : q.eval s=p.eval s := by simpa only [eval,hq] using he
  have hlen := hBest.shortest q hw
  rw [hq] at hlen
  omega

theorem length_of_bounded_frontiers {T W : ℕ} (short : Short G R T)
    (p : Deriv G R X) (hT : 1≤T) (hLit : ∀ {Y w}, R Y w → w.length≤T)
    (hw : ∀ d, p.frontierCount short d≤W) :
    p.yield.length≤(1+2*W*p.height)*T := by
  have aux {Y} (q : Deriv G R Y) :
      q.yield.length≤(1+2*(∑ d ∈ Finset.range q.height,q.frontierCount short d))*T := by
    induction q with
    | leaf rule =>
      exact hT.trans (Nat.le_mul_of_pos_left _ (by omega))
    | lit rule hn =>
      exact (hLit rule).trans (Nat.le_mul_of_pos_left _ (by omega))
    | unit r q ih =>
      simp only [yield,height,Finset.sum_range_succ']
      have h (d : ℕ) : (unit r q).frontierCount short (d+1)=q.frontierCount short d := rfl
      simp only [h]
      exact ih.trans (Nat.mul_le_mul_right _ (by omega))
    | fork r q u ihq ihu =>
      let k := max q.height u.height
      rw [height,Finset.sum_range_succ']
      have hs : (∑ d ∈ Finset.range k, (fork r q u).frontierCount short (d+1)) =
          (∑ d ∈ Finset.range k,q.frontierCount short d)+
          (∑ d ∈ Finset.range k,u.frontierCount short d) := by
        simp [frontierCount,frontier,List.sum_append,Finset.sum_add_distrib]
      rw [hs]
      by_cases hlong : T<(fork r q u).yield.length
      · have hzero : (fork r q u).frontierCount short 0=1 := by
          simp [frontierCount,frontier,hlong,Fragment.editable]
        rw [hzero]
        have hq := Finset.sum_le_sum_of_subset (s:=Finset.range q.height) (t:=Finset.range k) (f:=fun d => q.frontierCount short d)
          (fun _ h => Finset.mem_range.mpr ((Finset.mem_range.mp h).trans_le (Nat.le_max_left _ _)))
        have hu := Finset.sum_le_sum_of_subset (s:=Finset.range u.height) (t:=Finset.range k) (f:=fun d => u.frontierCount short d)
          (fun _ h => Finset.mem_range.mpr ((Finset.mem_range.mp h).trans_le (Nat.le_max_right _ _)))
        dsimp only at hq hu
        replace ihq := ihq.trans (Nat.mul_le_mul_right T (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hq) 1))
        replace ihu := ihu.trans (Nat.mul_le_mul_right T (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hu) 1))
        simp only [yield,List.length_append]
        refine (Nat.add_le_add ihq ihu).trans ?_
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      · exact (Nat.le_of_not_gt hlong).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hsum : (∑ d ∈ Finset.range p.height,p.frontierCount short d) ≤ p.height*W := by
    simpa only [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=Finset.range p.height) (fun d _ => hw d))
  refine (aux p).trans (Nat.mul_le_mul_right _ ?_)
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left 2 hsum).trans_eq (by ac_rfl)) 1

end P11.FixedTyping.BinaryCFG.LiteralExtension.Deriv
