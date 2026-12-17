import P10.CongruenceBound
import P10.BinarySwitchBridge

namespace P10
open scoped BigOperators

def JointlyFree {S : Signature.{0}} {A : Type} (a : Algebra S A) (f : S.Symbol)
    (v : Fin (S.arity f) → A) (J : Finset (Fin (S.arity f))) : Prop :=
  ∀ w, (∀ i, i ∉ J → w i=v i) → a.op f w=a.op f v

structure ValidRank {S : Signature.{0}} {A : Type} (a : Algebra S A) (ρ : A → Nat)
    (f : S.Symbol) (v : Fin (S.arity f) → A) (J : Finset (Fin (S.arity f))) : Prop where
  free : JointlyFree a f v J
  weak : ∀ i, i ∉ J → ρ (v i) ≤ ρ (a.op f v)

def RankAdmissible {S : Signature.{0}} {A : Type} (a : Algebra S A) (ρ : A → Nat) : Prop :=
  ∀ f v, ∃ J, ValidRank a ρ f v J

def CostRanking {S : Signature.{0}} {A : Type} (a : Algebra S A) (ρ : A → Nat) : Prop :=
  ∀ f v, ∃ J, ValidRank a ρ f v J ∧
    ∀ i j, i ∉ J → j ∉ J → ρ (v i)=ρ (a.op f v) → ρ (v j)=ρ (a.op f v) → i=j

theorem RTG.TypedMinimal.child {S : Signature.{0}} {A Q : Type} {g : RTG S Q}
    {a : Algebra S A} {q : Q} {f : S.Symbol} {qs : Fin (S.arity f) → Q}
    {cs : Fin (S.arity f) → Term S} (hr : g.rule q f qs)
    (hd : ∀ i, g.Derives (qs i) (cs i))
    (hm : g.TypedMinimal a q (.node f cs)) (j : Fin (S.arity f)) :
    g.TypedMinimal a (qs j) (cs j) := by
  let d : Context S := .step f j (fun i _ => cs i) .hole
  exact (Context.step_fill_child f cs j .hole (cs j) rfl).symm ▸ hm |>.descend
    (.step hr (fun i _ => hd i) (.hole _))

theorem RTG.free_child_small {S : Signature.{0}} {A Q : Type} {g : RTG S Q}
    {a : Algebra S A} {q : Q} {f : S.Symbol} {qs : Fin (S.arity f) → Q}
    {cs : Fin (S.arity f) → Term S} {J : Finset (Fin (S.arity f))}
    (hr : g.rule q f qs) (hd : ∀ i, g.Derives (qs i) (cs i))
    (hm : g.TypedMinimal a q (.node f cs)) (hJ : JointlyFree a f (fun i => (cs i).eval a) J)
    (j : Fin (S.arity f)) (hj : j ∈ J) {B : Nat}
    (hshort : ∃ t, g.Derives (qs j) t ∧ t.nodes ≤ B) :
    (cs j).nodes ≤ B := by
  classical
  obtain ⟨u,hu,hub⟩ := hshort
  let us := Function.update cs j u
  have hud (i : Fin (S.arity f)) : g.Derives (qs i) (us i) := by
    by_cases hi : i=j
    · subst i; simpa [us] using hu
    · simpa [us,Function.update_of_ne hi] using hd i
  have he : (Term.node f us).eval a = (Term.node f cs).eval a := by
    apply hJ
    intro i hi
    have hn : i≠j := fun h => hi (h.symm ▸ hj)
    simp [us,Function.update_of_ne hn]
  have hmin := hm _ (.node hr hud) he
  rw [Term.nodes_node,Term.nodes_node] at hmin
  by_contra! hn
  have hlt : (∑ i, (us i).nodes) < ∑ i, (cs i).nodes := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : i=j
      · subst i
        simpa [us] using hub.trans hn.le
      · simp [us,Function.update_of_ne hi]
    · exact ⟨j,Finset.mem_univ j,by simpa [us] using hub.trans_lt hn⟩
  omega

theorem RTG.validRank_big_child {S : Signature.{0}} {A Q : Type} {g : RTG S Q}
    {a : Algebra S A} {ρ : A → Nat} {q : Q} {f : S.Symbol} {qs : Fin (S.arity f) → Q}
    {cs : Fin (S.arity f) → Term S} {J : Finset (Fin (S.arity f))}
    {B k : Nat} (hr : g.rule q f qs) (hd : ∀ i, g.Derives (qs i) (cs i))
    (hm : g.TypedMinimal a q (.node f cs)) (hJ : ValidRank a ρ f (fun i => (cs i).eval a) J)
    (hk : ρ ((Term.node f cs).eval a)=k)
    (hord : ∀ q, ∃ t, g.Derives q t ∧ t.nodes ≤ B)
    (hlo : ∀ q t, g.Derives q t → g.TypedMinimal a q t → ρ (t.eval a)<k → t.nodes ≤ B)
    (j : Fin (S.arity f)) (hj : B < (cs j).nodes) :
    j∉J ∧ ρ ((cs j).eval a)=k := by
  have hnot : j∉J := fun hm' => (Nat.not_lt_of_ge
    (g.free_child_small hr hd hm hJ.free j hm' (hord _))) hj
  have hle := hJ.weak j hnot
  change ρ ((cs j).eval a) ≤ ρ ((Term.node f cs).eval a) at hle
  rw [hk] at hle
  refine ⟨hnot,le_antisymm hle (Nat.le_of_not_gt fun hn => (Nat.not_lt_of_ge
    (hlo _ _ (hd j) (hm.child hr hd j) hn)) hj)⟩

theorem RTG.ranking_frontier_width {S : Signature.{0}} {A Q : Type} {g : RTG S Q}
    {a : Algebra S A} {ρ : A → Nat} {q : Q} {t : Term S} {B k : Nat}
    (hR : CostRanking a ρ) (hd : g.Derives q t) (hm : g.TypedMinimal a q t)
    (hk : ρ (t.eval a)=k)
    (hord : ∀ q, ∃ t, g.Derives q t ∧ t.nodes ≤ B)
    (hlo : ∀ q t, g.Derives q t → g.TypedMinimal a q t → ρ (t.eval a)<k → t.nodes ≤ B) :
    t.bigLeaves B ≤ 1 := by
  classical
  induction hd with
  | @node q f qs cs hr hds ih =>
    obtain ⟨J,hJ,hunique⟩ := hR f (fun i => (cs i).eval a)
    have hb (j : Fin (S.arity f)) (hj : B < (cs j).nodes) :=
      g.validRank_big_child hr hds hm hJ hk hord hlo j hj
    have hs (j : Fin (S.arity f)) (hj : (cs j).nodes ≤ B) :
        (cs j).bigLeaves B=0 := by
      generalize hh : cs j = u at hj ⊢
      cases u with | node f cs => simp [Term.bigLeaves,Nat.not_lt.mpr hj]
    by_cases ht : B < (Term.node f cs).nodes
    · simp only [Term.bigLeaves,if_pos ht,max_le_iff,le_refl,true_and]
      by_cases hex : ∃ j, B < (cs j).nodes
      · obtain ⟨j,hj⟩ := hex
        have hjk := hb j hj
        rw [Finset.sum_eq_single j]
        · exact ih j (hm.child hr hds j) hjk.2
        · intro i _ hij
          apply hs
          by_contra! hbi
          have hki := hb i hbi
          exact hij (hunique i j hki.1 hjk.1
            (hki.2.trans hk.symm) (hjk.2.trans hk.symm))
        · exact fun h => False.elim (h (Finset.mem_univ j))
      · have hh : ∀ i, (cs i).bigLeaves B=0 :=
          fun i => hs i (Nat.le_of_not_gt fun h => hex ⟨i,h⟩)
        simp [hh]
    · simp [Term.bigLeaves,ht]

def rankRecurrence (μ r θ : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => μ*(1+r*max θ (rankRecurrence μ r θ k))

theorem rankRecurrence_mono (μ r θ : Nat) (hμ : 1≤μ) (hr : 1≤r) (k : Nat) :
    rankRecurrence μ r θ k ≤ rankRecurrence μ r θ (k+1) := by
  rw [rankRecurrence]
  calc
    _ ≤ r * max θ (rankRecurrence μ r θ k) := (le_max_right _ _).trans
      (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right _ hr)
    _ ≤ 1 + r * max θ (rankRecurrence μ r θ k) := Nat.le_add_left _ _
    _ ≤ _ := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right _ hμ

theorem Term.height_pos {S : Signature} (t : Term S) : 1 ≤ t.height := by
  cases t with | node f cs => simp [Term.height]
theorem RTG.typedThickness_of_ranking {S : Signature.{0}} {A Q : Type}
    [Fintype A] [Fintype Q] (g : RTG S Q) (a : Algebra S A) (ρ : A → Nat) (K r : Nat)
    (hK : ∀ p, ρ p ≤ K) (hR : CostRanking a ρ)
    (hp : ∀ q, g.productive q) (hr : ∀ q f qs, g.rule q f qs → S.arity f ≤ r) :
    g.typedThickness a ≤ rankRecurrence (g.realizedPairs a).card r g.ordinaryThickness (K+1) := by
  classical
  let μ := (g.realizedPairs a).card
  let θ := g.ordinaryThickness
  have each (k : Nat) : ∀ q t, g.Derives q t → g.TypedMinimal a q t →
      ρ (t.eval a) = k → t.nodes ≤ rankRecurrence μ r θ (k+1) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro q t hd hm hk
      have hh := g.height_le_realizedPairs hd hm
      have hμ : 1≤μ := t.height_pos.trans hh
      let B := max θ (rankRecurrence μ r θ k)
      by_cases hzero : r=0
      · rw [g.nodes_of_nullary_derivation hd (hzero ▸ hr),rankRecurrence,hzero]
        simpa using hμ
      have hrpos : 1≤r := by omega
      have hm' := monotone_nat_of_le_succ (rankRecurrence_mono μ r θ hμ hrpos)
      have hlo (q' : Q) (t' : Term S) (hd' : g.Derives q' t')
          (hm'':g.TypedMinimal a q' t') (hlt : ρ (t'.eval a)<k) : t'.nodes ≤ B :=
        (ih _ hlt q' t' hd' hm'' rfl).trans ((hm' (by omega)).trans (le_max_right _ _))
      have hord (q : Q) : ∃ u, g.Derives q u ∧ u.nodes≤B := by
        obtain ⟨u,hu,hus⟩ := g.ordinaryThickness_attains q (hp q)
        exact ⟨u,hu,hus.trans (le_max_left _ _)⟩
      have hwidth := g.ranking_frontier_width hR hd hm hk hord hlo
      have hbound := g.typedMinimal_nodes_bound (threshold := B) hd hm hrpos hr
      rw [rankRecurrence]
      change t.nodes ≤ μ*(1+r*B)
      have hstep : B+t.bigLeaves B*μ*(1+(r-1)*B) ≤ B+μ*(1+(r-1)*B) := by
        apply Nat.add_le_add_left
        exact Nat.mul_le_mul_right _ (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right μ hwidth)
      have hfin : B+μ*(1+(r-1)*B) ≤ μ*(1+r*B) := by
        calc
          _ ≤ μ*B+μ*(1+(r-1)*B) := Nat.add_le_add_right
            (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right B hμ) _
          _ = _ := by
            rw [← Nat.mul_add]
            congr 1
            have hre : r=1+(r-1) := by omega
            conv_rhs => rw [hre, Nat.add_mul, Nat.one_mul]
            omega
      exact hbound.trans (hstep.trans hfin)
  unfold RTG.typedThickness
  apply Finset.sup_le
  intro p hm
  obtain ⟨t,⟨hd,he⟩,hs,hmin⟩ := minimumSize_attains ((g.mem_realizedPairs a p).mp hm)
  have mm : g.TypedMinimal a p.1 t := fun u hu hv => hmin _ ⟨hu,hv.trans he⟩
  have hμ : 1≤μ := t.height_pos.trans (g.height_le_realizedPairs hd mm)
  rw [← hs]
  by_cases hz : r = 0
  · rw [g.nodes_of_nullary_derivation hd (hz ▸ hr),rankRecurrence,hz,Nat.zero_mul,Nat.add_zero,Nat.mul_one]
    exact hμ
  exact (each _ _ _ hd mm rfl).trans
    ((monotone_nat_of_le_succ (rankRecurrence_mono μ r θ hμ (by omega))) (Nat.succ_le_succ (hK _)))

end P10
