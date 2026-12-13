import P13.FanOneGrammar
import P13.MCFGResetCost

/-! A real designated CFG rule occurrence translates to a real
occurrence of its MCFG rule, not just to some tree for the same
terminal word. This preserves successful rule-use thickness. -/
namespace P13.MCFG.FanOne
open P11.FixedTyping P13.OriginalThickness FreeMonoid

variable {A N : Type*} (G : GeneralCFG N A) (hPos : PositiveRules G)

theorem uses_children {r : G.RuleName} {ss : List (A⊕N)} {w : List A}
    (p : OriginalThickness.Uses G r ss w) :
    ∃ (kids : Children G ss) (i : Fin (children ss).length),
      childWord G kids=ofList w ∧
      MCFG.Uses (shape r.val.1 r.val.2 (hPos r.val r.property)) (kids i) := by
  induction p with
  | here hr pv =>
    obtain ⟨kids,hWord⟩ := parse_children G hPos hr
    obtain ⟨rest,hRest⟩ := parse_children G hPos pv
    let t := node G r.property (hPos r.val r.property) kids
    refine ⟨childCons G t rest,(0 : Fin ((children _).length+1)),?_,?_⟩
    · rw [childWord_node,node_eval,hWord,hRest,ofList_append]
    · exact .root (legal_shape G r.property _) kids
  | @letter a ss w p ih =>
    obtain ⟨kids,i,hW,hUse⟩ := ih
    exact ⟨kids,i,by rw [childWord_literals,hW]; rfl,hUse⟩
  | @body X rhs rest u v hr p q ih =>
    obtain ⟨kids,j,hWord,hUse⟩ := ih
    obtain ⟨rest',hRest⟩ := parse_children G hPos q
    let t := node G hr (hPos (X,rhs) hr) kids
    refine ⟨childCons G t rest',(0 : Fin ((children _).length+1)),?_,?_⟩
    · rw [childWord_node,node_eval,hWord,hRest,ofList_append]
    · exact MCFG.Uses.down j hUse
  | @later X rhs rest u v hr p q ih =>
    obtain ⟨kids,hWord⟩ := parse_children G hPos p
    obtain ⟨rest',j,hRest,hUse⟩ := ih
    let t := node G hr (hPos (X,rhs) hr) kids
    refine ⟨childCons G t rest',j.succ,?_,hUse⟩
    rw [childWord_node,node_eval,hWord,hRest,ofList_append]

theorem uses_tree {r : G.RuleName} {X : N} {w : List A}
    (p : OriginalThickness.Uses G r [.inr X] w) :
    ∃ t : Tree (grammar G) X, MCFG.Uses (shape r.val.1 r.val.2 (hPos r.val r.property)) t ∧
      treeWord G t=ofList w := by
  obtain ⟨kids,i,hW,hUse⟩ := uses_children G hPos p
  let j : Fin (children [(Sum.inr X : A⊕N)]).length := (0 : Fin 1)
  have hi : i=j := by
    apply Fin.ext
    have h := i.isLt
    change i.val < 1 at h
    change i.val = 0
    omega
  subst i
  refine ⟨kids j,hUse,?_⟩
  change treeWord G (kids j)*1=ofList w at hW
  simpa only [mul_one] using hW

include hPos in
theorem thickness {start : N} {T : ℕ} (hInit : G.initial={start})
    (hT : RuleThickness G T) : ThicknessLE (grammar G) start T := by
  intro X r hr
  obtain ⟨xs,hp,hRule,rfl⟩ := hr
  let original : G.RuleName := ⟨(X,xs),hRule⟩
  obtain ⟨Y,hY,w,hUse,hLen⟩ := hT.2 original
  have hYY : Y=start := Finset.mem_singleton.mp (hInit ▸ hY)
  subst Y
  obtain ⟨t,hUse,hW⟩ := uses_tree G hPos hUse
  refine ⟨t,hUse,?_⟩
  change (treeWord G t).length ≤ T
  rw [hW]
  exact hLen

end P13.MCFG.FanOne
