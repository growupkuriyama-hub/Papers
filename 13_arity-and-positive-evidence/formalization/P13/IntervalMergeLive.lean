import P13.IntervalMergeCounted

/-! Successful-use trimming preserves the ordinary shortest-nonterminal
measure exactly, not just an upper bound. Every original live label
has at least one live decorated copy. -/
namespace P13.IntervalMerge.Whole

open P11.FixedTyping P13.MCFG P13.Lower Native
open scoped BigOperators
variable {A N : Type*} (G : Grammar A N) (O : OrderedOnly G)

noncomputable def liftTree {X : N} (t : Tree G X) (b : Cuts (G.fan X)) :
    Tree (grammar G O) ⟨X,b⟩ :=
  match t with
  | .node r hr kids =>
    .node (liftShape G b r (O X r hr)) ⟨r,hr,rfl⟩
      (fun i => liftTree (kids i) (childCuts r.template b (G.fan_pos X) (O X r hr)
        (fun j => G.fan_pos (r.child j)) i))

theorem liftTree_eval {X : N} (t : Tree G X) (b : Cuts (G.fan X)) :
    (liftTree G O t b).eval=mergeTuple b (G.fan_pos X) t.eval := by
  induction t with
  | @node X r hr kids ih =>
    let P := liftShape G b r (O X r hr)
    let cut (j : Fin r.rank) := childCuts r.template b (G.fan_pos X) (O X r hr)
      (fun j => G.fan_pos (r.child j)) j
    change P.template.eval (fun j => (liftTree G O (kids j) (cut j)).eval)=_
    have he : (fun j => (liftTree G O (kids j) (cut j)).eval)=
        (fun j => mergeTuple (cut j) (G.fan_pos (r.child j)) (kids j).eval) :=
      funext (fun j => ih j (cut j))
    exact (congrArg P.template.eval he).trans
      (liftShape_evaluates G b r (O X r hr) (fun j => (kids j).eval))

theorem liftTree_uses {X Y : N} {r : Shape A N G.fan X} (hr : r∈G.rules X)
    {t : Tree G Y} (h : Uses r t) (b : Cuts (G.fan Y)) :
    ∃ b' : Cuts (G.fan X), Uses (liftShape G b' r (O X r hr)) (liftTree G O t b) := by
  induction h with
  | root h kids => exact ⟨b,.root _ _⟩
  | @down Y q h kids i sub ih =>
    let cut := childCuts q.template b (G.fan_pos Y) (O Y q h) (fun j => G.fan_pos (q.child j)) i
    obtain ⟨b',hb'⟩ := ih cut
    exact ⟨b',.down i hb'⟩

variable {G O}

theorem graft_preserves_local_uses {X Y : N} {r : Shape A N G.fan X} {a : Tree G Y}
    (ha : Uses r a) (t : Tree G X) :
    ∃ a' : Tree G Y,∀ (Z : N) (q : Shape A N G.fan Z), Uses q t → Uses q a' := by
  classical
  induction ha with
  | root _ _ => exact ⟨t,fun _ _ h => h⟩
  | @down Y p hp kids i sub ih =>
    obtain ⟨k,hk⟩ := ih
    let newKids (j : Fin p.rank) := if h : i=j then h ▸ k else kids j
    refine ⟨.node p hp newKids,fun Z q hq => Uses.down i ?_⟩
    simpa [newKids] using hk Z q hq

section Trim

variable (C : CountedMCFG A N) (O : OrderedOnly C.grammar)

theorem decorated_live_copies {X : N} (h : Successful.LiveLabel C X) :
    ∃ b : Cuts (C.grammar.fan X), Successful.LiveLabel (normalized C O) ⟨X,b⟩ := by
  obtain ⟨r,t,hr⟩ := h
  have leg := Successful.LiveRule.legal C (show Successful.LiveRule C r from ⟨t,hr⟩)
  obtain ⟨b,hb⟩ := liftTree_uses C.grammar O leg hr (startCut C)
  exact ⟨b,liftShape C.grammar b r (O X r leg),liftTree C.grammar O t (startCut C),hb⟩

theorem local_yield_survives {Y : Successful.Retained (normalized C O)}
    (t : Tree (normalized C O).grammar Y.val) :
    ∃ q : Tree (Successful.grammar (normalized C O)) Y,q.eval=t.eval := by
  obtain ⟨r,a,hA⟩ := Y.property
  obtain ⟨a',hA'⟩ := graft_preserves_local_uses hA t
  have h : Successful.AllUsed (normalized C O) t := fun Z q hQ => ⟨a',hA' Z q hQ⟩
  exact ⟨Successful.lift (normalized C O) t h,Successful.lift_eval (normalized C O) t h⟩

theorem retained_minimum (P : ShortPlan C.grammar) (Y : Successful.Retained (normalized C O)) :
    ∃ q : Tree (Successful.grammar (normalized C O)) Y,
      q.weight=P.τ Y.val.1 ∧ ∀ t : Tree (Successful.grammar (normalized C O)) Y,q.weight≤t.weight := by
  obtain ⟨q,hQ⟩ := local_yield_survives C O (liftTree C.grammar O (P.tree Y.val.1) Y.val.2)
  have hWeight : q.weight=P.τ Y.val.1 := by
    unfold Tree.weight ShortPlan.τ
    rw [hQ,liftTree_eval,mergeTuple_totalLength]
    rfl
  refine ⟨q,hWeight,fun t => ?_⟩
  obtain ⟨v,hV⟩ := Successful.lower_tree (normalized C O) t
  obtain ⟨u,hU⟩ := backward C.grammar O v
  rw [hWeight,Tree.weight,←hV,hU,mergeTuple_totalLength]
  exact P.least Y.val.1 u

noncomputable def retainedShortPlan (P : ShortPlan C.grammar) :
    ShortPlan (Successful.grammar (normalized C O)) where
  tree := fun Y => (retained_minimum C O P Y).choose
  least := fun Y => (retained_minimum C O P Y).choose_spec.2

theorem retainedShortPlan_τ (P : ShortPlan C.grammar) (Y : Successful.Retained (normalized C O)) :
    (retainedShortPlan C O P).τ Y=P.τ Y.val.1 := (retained_minimum C O P Y).choose_spec.1

def maxTau [Fintype N] (P : ShortPlan C.grammar) := (Finset.univ : Finset N).sup P.τ

theorem maxTau_preserved [Fintype N] (P : ShortPlan C.grammar) (h : ∀ X,Successful.LiveLabel C X) :
    (Finset.univ : Finset (Successful.Retained (normalized C O))).sup
      (retainedShortPlan C O P).τ = maxTau C P := by
  apply le_antisymm
  · apply Finset.sup_le
    intro Y _
    rw [retainedShortPlan_τ]
    exact Finset.le_sup (f:=P.τ) (Finset.mem_univ _)
  · apply Finset.sup_le
    intro X _
    obtain ⟨b,hb⟩ := decorated_live_copies C O (h X)
    let Y : Successful.Retained (normalized C O) := ⟨⟨X,b⟩,hb⟩
    have hh : (retainedShortPlan C O P).τ Y≤
        (Finset.univ : Finset (Successful.Retained (normalized C O))).sup (retainedShortPlan C O P).τ :=
      Finset.le_sup (Finset.mem_univ _)
    exact (retainedShortPlan_τ C O P Y).symm.trans_le hh

end Trim
end P13.IntervalMerge.Whole
