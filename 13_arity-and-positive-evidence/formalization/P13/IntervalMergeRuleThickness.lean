import P13.MCFGTrimCounted

/-! The manuscript's quantity conversion for a reduced counted MCFG:
a simple marked dependency path, filled by ordinary shortest tuples,
costs at most g times (1+tau). Non-adjacency is not used. -/
namespace P13.IntervalMerge
open P11.FixedTyping P13.MCFG P13.MCFG.FanOne P13.Lower
open scoped BigOperators
variable {A N : Type*} {G : Grammar A N}

inductive RuleSpine (G : Grammar A N) {X : N} (p : Shape A N G.fan X) : N→Type _
  | done : p∈G.rules X → RuleSpine G p X
  | step {Y : N} (r : Shape A N G.fan Y) : r∈G.rules Y →
      (j : Fin r.rank) → RuleSpine G p (r.child j) → RuleSpine G p Y

namespace RuleSpine
variable {X Y : N} {p : Shape A N G.fan X}

def length : {Z : N} → RuleSpine G p Z → ℕ
  | _,.done _ => 1
  | _,.step _ _ _ s => s.length+1

def roster : {Z : N} → RuleSpine G p Z → List (RuleId G)
  | _,.done _ => [⟨X,p⟩]
  | Z,.step r _ _ s => ⟨Z,r⟩::s.roster

def vertices {Z} (s : RuleSpine G p Z) : List N := s.roster.map Sigma.fst

theorem from_uses {t : Tree G Y} (h : Uses p t) : Nonempty (RuleSpine G p Y) := by
  induction h with
  | root hp _ => exact ⟨.done hp⟩
  | @down Y r hr kids j _ ih =>
    obtain ⟨q⟩ := ih
    exact ⟨.step r hr j q⟩

theorem at_head (s : RuleSpine G p Y) {Z : N} (h : Z∈s.vertices) :
    ∃ s' : RuleSpine G p Z,s'.length≤s.length := by
  induction s with
  | done hp =>
    have he : Z=X := List.mem_singleton.mp h
    subst Z
    exact ⟨.done hp,le_rfl⟩
  | @step Y r hr j s ih =>
    rcases List.mem_cons.mp h with rfl|hs
    · exact ⟨.step r hr j s,le_rfl⟩
    · obtain ⟨q,hQ⟩ := ih hs
      exact ⟨q,hQ.trans (Nat.le_succ _)⟩

theorem simple (s : RuleSpine G p Y)
    (h : ∀ s' : RuleSpine G p Y,s.length≤s'.length) : s.vertices.Nodup := by
  induction s with
  | done hp => exact List.nodup_singleton _
  | @step Y r hr j s ih =>
    change (Y::s.vertices).Nodup
    refine List.nodup_cons.mpr ⟨?_,ih (fun q => Nat.le_of_succ_le_succ (h (.step r hr j q)))⟩
    intro hY
    obtain ⟨q,hq⟩ := s.at_head hY
    exact (Nat.not_succ_le_self _) ((h q).trans hq)

theorem simple_exists {t : Tree G Y} (h : Uses p t) :
    ∃ s : RuleSpine G p Y,s.vertices.Nodup := by
  classical
  obtain ⟨s⟩ := from_uses h
  let P (n : ℕ) := ∃ s : RuleSpine G p Y,s.length=n
  have hP : ∃ n,P n := ⟨s.length,s,rfl⟩
  obtain ⟨q,hq⟩ := Nat.find_spec hP
  exact ⟨q,q.simple (fun z => hq.trans_le (Nat.find_min' hP (show P z.length from ⟨z,rfl⟩)))⟩

theorem roster_legal (s : RuleSpine G p Y) (q : RuleId G) (h : q∈s.roster) :
    q.2∈G.rules q.1 := by
  induction s with
  | done hp =>
    have he : q=⟨X,p⟩ := List.mem_singleton.mp h
    subst q
    exact hp
  | step r hr j s ih =>
    rcases List.mem_cons.mp h with rfl|hs
    · exact hr
    · exact ih hs

theorem roster_nodup (s : RuleSpine G p Y) (h : s.vertices.Nodup) : s.roster.Nodup :=
  List.Nodup.of_map Sigma.fst h

noncomputable def fill (P : ShortPlan G) {Z : N} : RuleSpine G p Z → Tree G Z
  | .done h => P.resetChildren p h
  | .step r hr j s =>
    .node r hr (fun i => if h : j=i then h ▸ fill P s else P.tree (r.child i))

theorem uses_fill (P : ShortPlan G) (s : RuleSpine G p Y) : Uses p (s.fill P) := by
  classical
  induction s with
  | done h => exact .root h _
  | step r hr j s ih =>
    refine .down j ?_
    simpa only [dif_pos rfl] using ih

theorem fill_cost (P : ShortPlan G) (τ : ℕ) (hP : ∀ X,P.τ X≤τ) (s : RuleSpine G p Y) :
    (s.fill P).weight≤((s.roster.map ruleCost).sum)*(1+τ) := by
  classical
  have local_le {Z : N} (q : Shape A N G.fan Z) :
      letters (List.ofFn q.template.body).flatten + q.rank*τ≤ruleCost (⟨Z,q⟩ : RuleId G)*(1+τ) := by
    have hL : letters (List.ofFn q.template.body).flatten≤ruleCost (⟨Z,q⟩ : RuleId G) := by
      change _≤1+q.rank+letters (List.ofFn q.template.body).flatten+(readVars (List.ofFn q.template.body).flatten).length
      omega
    have hR : q.rank≤ruleCost (⟨Z,q⟩ : RuleId G) := by
      change _≤1+q.rank+letters (List.ofFn q.template.body).flatten+(readVars (List.ofFn q.template.body).flatten).length
      omega
    calc
      _ ≤ ruleCost (⟨Z,q⟩ : RuleId G)+ruleCost (⟨Z,q⟩ : RuleId G)*τ :=
        Nat.add_le_add hL (Nat.mul_le_mul_right _ hR)
      _ = _ := by rw [Nat.mul_add,Nat.mul_one]
  induction s with
  | done hp =>
    rw [fill,ShortPlan.resetChildren_weight]
    have hSum : (List.ofFn fun i : Fin p.rank => P.τ (p.child i)).sum≤p.rank*τ := by
      simp only [List.sum_ofFn]
      exact (Finset.sum_le_sum (fun i _ => hP (p.child i))).trans_eq (by simp)
    simpa only [ShortPlan.ruleWeight,roster,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using
      (Nat.add_le_add_left hSum _).trans (local_le p)
  | @step Y r hr j s ih =>
    let kids (i : Fin r.rank) := if h : j=i then h ▸ s.fill P else P.tree (r.child i)
    have hk : ∀ i : Fin r.rank,(kids i).weight≤τ+(s.fill P).weight*(if i=j then 1 else 0) := by
      intro i
      by_cases hi : i=j
      · subst i
        simp [kids]
      · simpa [kids,hi,Ne.symm hi,ShortPlan.τ] using hP (r.child i)
    have hSum : (List.ofFn fun i : Fin r.rank => (kids i).weight).sum≤r.rank*τ+(s.fill P).weight := by
      rw [List.sum_ofFn]
      apply (Finset.sum_le_sum (fun i _ => hk i)).trans_eq
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      simp
    change TupleContext.totalLength (Tree.node r hr kids).eval≤_
    rw [Tree.node_weight]
    have hB := local_le r
    change _≤(ruleCost (⟨Y,r⟩ : RuleId G)+(s.roster.map ruleCost).sum)*(1+τ)
    rw [Nat.add_mul]
    unfold Tree.weight at ih hSum
    omega

end RuleSpine

theorem counted_thickness_from_short [Fintype N] (C : CountedMCFG A N)
    (P : ShortPlan C.grammar) (τ : ℕ) (hP : ∀ X,P.τ X≤τ)
    (hLive : ∀ X (r : Shape A N C.grammar.fan X),r∈C.grammar.rules X →
      ∃ t : Tree C.grammar C.start,Uses r t) :
    ThicknessLE C.grammar C.start (C.g*(1+τ)) := by
  classical
  intro X r hr
  obtain ⟨t,ht⟩ := hLive X r hr
  obtain ⟨s,hs⟩ := RuleSpine.simple_exists ht
  refine ⟨s.fill P,s.uses_fill P,(s.fill_cost P τ hP).trans (Nat.mul_le_mul_right _ ?_)⟩
  have hAttach : s.roster.toFinset⊆C.ruleTable :=
    fun q hq => (C.exactRules q).mpr (s.roster_legal q (List.mem_toFinset.mp hq))
  have hEq (qs : List (RuleId C.grammar)) (hN : qs.Nodup) :
      (qs.map ruleCost).sum=∑ q∈qs.toFinset,ruleCost q := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      obtain ⟨hNot,hNext⟩ := List.nodup_cons.mp hN
      rw [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert (by simpa using hNot),ih hNext]
  rw [hEq _ (s.roster_nodup hs)]
  exact (Finset.sum_le_sum_of_subset hAttach).trans ((Nat.le_add_left _ _).trans (le_max_right _ _))

end P13.IntervalMerge
