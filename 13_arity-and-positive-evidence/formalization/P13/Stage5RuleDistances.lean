import P13.GeometryExactTrimRepair
import P13.MarkedThicknessExact

/-! Stage 5, Lemma 2.4(b): the minimum yield with one marked rule
equals the unmarked start minimum plus the shortest weighted
dependency path plus the marked rule's own excess. No assumption
of strictly positive dependency weights is made. -/
namespace P13.MCFG.Stage5
open P13.Lower P13.TupleContext
open scoped BigOperators

variable {A N : Type*} {G : Grammar A N}

/-- The manuscript writes these nonnegative node charges as δ. -/
def Tree.excess (P : ShortPlan G) : {X : N} → Tree G X → ℕ
  | _, .node r _ kids => P.debit r+(List.ofFn (fun i => Tree.excess P (kids i))).sum

theorem tree_weight_telescope (P : ShortPlan G) {X : N} (t : Tree G X) :
    t.weight=P.τ X+Tree.excess P t := by
  induction t with
  | @node X r hr kids ih =>
    have hAt : P.ruleWeight r=P.τ X+P.debit r :=
      (P.resetChildren_weight r hr).symm.trans (P.local_reset_balance r hr)
    change _=P.τ X+(P.debit r+(List.ofFn (fun i => Tree.excess P (kids i))).sum)
    rw [Tree.weight,Tree.node_weight]
    change letters (List.ofFn r.template.body).flatten+
      (List.ofFn (fun i => (kids i).weight)).sum=_
    have hMap : (fun i => (kids i).weight)=(fun i => P.τ (r.child i)+Tree.excess P (kids i)) :=
      funext ih
    rw [hMap]
    simp only [List.sum_ofFn,Finset.sum_add_distrib]
    simp only [ShortPlan.ruleWeight,List.sum_ofFn] at hAt
    omega

/-- A dependency edge records its actual rule and child slot, not
only the pair of labels. Parallel edges may have different costs. -/
inductive DependencyPath (G : Grammar A N) : N→N→Type _
  | nil (X : N) : DependencyPath G X X
  | cons {X Y : N} (r : Shape A N G.fan X) : r∈G.rules X →
      (j : Fin r.rank) → DependencyPath G (r.child j) Y → DependencyPath G X Y

namespace DependencyPath

def cost (P : ShortPlan G) : {X Y : N}→DependencyPath G X Y→ℕ
  | _,_,.nil _ => 0
  | _,_,.cons r _ _ p => P.debit r + p.cost P

def vertices : {X Y : N}→DependencyPath G X Y→List N
  | _,_,.nil X => [X]
  | X,_,.cons _ _ _ p => X::p.vertices

def edgeCount : {X Y : N}→DependencyPath G X Y→ℕ
  | _,_,.nil _ => 0
  | _,_,.cons _ _ _ p => p.edgeCount+1

theorem vertex_count {X Y : N} (p : DependencyPath G X Y) :
    p.vertices.length=p.edgeCount+1 := by
  induction p with
  | nil => rfl
  | cons _ _ _ p ih => simp [vertices,edgeCount,ih]

def frame (P : ShortPlan G) : {X Y : N}→DependencyPath G X Y→TreeFrame G X Y
  | _,_,.nil X => .hole X
  | _,_,.cons r h j p => .node r h (fun i => P.tree (r.child i)) j (p.frame P)

theorem frame_telescope (P : ShortPlan G) {X Y : N} (p : DependencyPath G X Y) (t : Tree G Y) :
    ((p.frame P).plug t).weight + P.τ Y =
       P.τ X + p.cost P + t.weight := by
  induction p with
  | nil X => simp [frame,TreeFrame.plug,cost,Nat.add_comm]
  | @cons X Y r hr j p ih =>
    let D : TreeFrame G X (r.child j) := .node r hr (fun k => P.tree (r.child k)) j (.hole _)
    have hBal := D.plug_balance ((p.frame P).plug t) (P.tree (r.child j))
    have hPlug : D.plug (P.tree (r.child j))=P.resetChildren r hr := by
      unfold D TreeFrame.plug ShortPlan.resetChildren
      simp [TreeFrame.plug]
    rw [hPlug,P.local_reset_balance r hr] at hBal
    change (((DependencyPath.cons r hr j p).frame P).plug t).weight+P.τ Y=_
    change (D.plug ((p.frame P).plug t)).weight+P.τ Y=P.τ X+(P.debit r+p.cost P)+t.weight
    change (D.plug ((p.frame P).plug t)).weight+P.τ (r.child j)=
      P.τ X+P.debit r+((p.frame P).plug t).weight at hBal
    have hI := ih t
    omega

theorem uses_plug (P : ShortPlan G) {X Y Z : N}
    (p : DependencyPath G X Y) {r : Shape A N G.fan Z} {t : Tree G Y} (h : Uses r t) :
    Uses r ((p.frame P).plug t) := by
  induction p with
  | nil => exact h
  | cons _ _ j _ ih =>
    apply Uses.down j
    simpa only [Function.update_self] using ih h

/-- A repeated label can be dropped even when the skipped edges
have cost zero. Pick a simple suffix at the earlier label. -/
theorem suffix_at (P : ShortPlan G) {X Y Z : N} (p : DependencyPath G X Y)
    (hN : p.vertices.Nodup) (h : Z∈p.vertices) :
    ∃ q : DependencyPath G Z Y,q.vertices.Nodup ∧ q.cost P≤p.cost P := by
  induction p with
  | nil X =>
    have hZ : Z=X := List.mem_singleton.mp h
    subst Z
    exact ⟨.nil X,hN,le_rfl⟩
  | @cons X Y r hr j p ih =>
    rcases List.mem_cons.mp h with eq|h
    · subst Z
      exact ⟨.cons r hr j p,hN,le_rfl⟩
    · have hTail : p.vertices.Nodup := (List.nodup_cons.mp hN).2
      obtain ⟨q,hQ,hCost⟩ := ih hTail h
      exact ⟨q,hQ,hCost.trans (Nat.le_add_left _ _)⟩

theorem simplify (P : ShortPlan G) {X Y : N} (p : DependencyPath G X Y) :
    ∃ q : DependencyPath G X Y,q.vertices.Nodup ∧ q.cost P≤p.cost P := by
  classical
  induction p with
  | nil X => exact ⟨.nil X,List.nodup_singleton _,le_rfl⟩
  | @cons X Y r hr j p ih =>
    obtain ⟨q,hN,hCost⟩ := ih
    by_cases hX : X∈q.vertices
    · obtain ⟨u,hU,hUle⟩ := q.suffix_at P hN hX
      exact ⟨u,hU,(hUle.trans hCost).trans (Nat.le_add_left _ _)⟩
    · exact ⟨.cons r hr j q,List.nodup_cons.mpr ⟨hX,hN⟩,Nat.add_le_add_left hCost _⟩

theorem short_simplify [Fintype N] (P : ShortPlan G) {X Y : N} (p : DependencyPath G X Y) :
    ∃ q : DependencyPath G X Y,q.edgeCount<Fintype.card N ∧ q.cost P≤p.cost P := by
  classical
  obtain ⟨q,hN,hCost⟩ := p.simplify P
  have hc : q.vertices.length≤Fintype.card N := by
    rw [←List.toFinset_card_of_nodup hN]
    exact Finset.card_le_univ _
  rw [vertex_count] at hc
  exact ⟨q,hc,hCost⟩

end DependencyPath

theorem marked_path_cost_le (P : ShortPlan G) {X Y : N} {r : Shape A N G.fan Y} {t : Tree G X}
    (h : Uses r t) :
    ∃ p : DependencyPath G X Y,p.cost P+P.debit r≤Tree.excess P t := by
  induction h with
  | root hr kids =>
    exact ⟨.nil _,by simp [DependencyPath.cost,Tree.excess]⟩
  | @down X q hq kids j sub ih =>
    obtain ⟨p,hP⟩ := ih
    refine ⟨.cons q hq j p,?_⟩
    change P.debit q+p.cost P+P.debit r≤P.debit q+(List.ofFn (fun i => Tree.excess P (kids i))).sum
    rw [List.sum_ofFn]
    have hJ : Tree.excess P (kids j)≤∑ i,Tree.excess P (kids i) :=
      Finset.single_le_sum (f:=fun i : Fin q.rank => Tree.excess P (kids i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

theorem marked_path_realize (P : ShortPlan G) {X Y : N} (r : Shape A N G.fan Y)
    (hr : r∈G.rules Y) (p : DependencyPath G X Y) :
    ∃ t : Tree G X, Uses r t ∧ t.weight=P.τ X+p.cost P+P.debit r := by
  let base := P.resetChildren r hr
  refine ⟨(p.frame P).plug base,p.uses_plug P (.root hr _),?_⟩
  have hF := p.frame_telescope P base
  have hAt := P.local_reset_balance r hr
  change base.weight=P.τ Y+P.debit r at hAt
  omega

theorem marked_minimum_iff_path (P : ShortPlan G) {start Y : N} (r : Shape A N G.fan Y)
    (hr : r∈G.rules Y) (T : ℕ) :
    (∃ t : Tree G start, Uses r t ∧ t.weight≤T) ↔
      ∃ p : DependencyPath G start Y,P.τ start+p.cost P+P.debit r≤T := by
  constructor
  · rintro ⟨t,ht,hT⟩
    obtain ⟨p,hP⟩ := marked_path_cost_le P ht
    have he := tree_weight_telescope P t
    exact ⟨p,by omega⟩
  · rintro ⟨p,hP⟩
    obtain ⟨t,ht,hT⟩ := marked_path_realize P r hr p
    exact ⟨t,ht,hT.trans_le hP⟩


/-- Independent check against the older marked-bit implementation,
for each rule and each proposed bound, before replacing its algorithm. -/
theorem marked_bit_iff_weighted_path {k : ℕ} (C : CountedMCFG A N) (names : (N×Bool)≃Fin k)
    [DecidableEq (MCFG.FanOne.RuleId C.grammar)] (P : ShortPlan C.grammar)
    (r : MCFG.FanOne.RuleId C.grammar) (hr : r∈C.ruleTable) (T : ℕ) :
    MarkedThickness.leastUse C names r≤WeightedDerivation.liftCost T ↔
      ∃ p : DependencyPath C.grammar C.start r.1,P.τ C.start+p.cost P+P.debit r.2≤T :=
  (MarkedThickness.leastUse_iff C names r T).trans
    (marked_minimum_iff_path P r.2 ((C.exactRules _).mp hr) T)

end P13.MCFG.Stage5
