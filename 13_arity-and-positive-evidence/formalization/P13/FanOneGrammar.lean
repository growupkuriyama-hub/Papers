import P13.FanOneRule
import P13.OriginalRuleUseTools

/-! Translate positive literal CFG rules to well-formed fan-out-one
MCFG rules, with a parse-to-tree proof in the same semantics used
by the completion upper bound. -/
namespace P13.MCFG.FanOne
open P11.FixedTyping FreeMonoid

variable {A N : Type*} (G : GeneralCFG N A)

def PositiveRules : Prop := ∀ r∈G.rules, r.2≠[]

def grammar : Grammar A N where
  fan := fun _ => 1
  fan_pos := fun _ => by decide
  rules := fun X => {r | ∃ (xs : List (A⊕N)) (hp : xs≠[]), (X,xs)∈G.rules ∧ r=shape X xs hp}

theorem good : (grammar G).Good := by
  intro X r hr
  obtain ⟨xs,hpos,_,rfl⟩ := hr
  exact ⟨shape_ordered X xs hpos,shape_nonadjacent X xs hpos⟩

theorem legal_shape {X : N} {xs : List (A⊕N)} (hr : (X,xs)∈G.rules) (hp : xs≠[]) :
    shape X xs hp∈(grammar G).rules X := ⟨xs,hp,hr,rfl⟩

def treeWord {X : N} (t : Tree (grammar G) X) : Word A := (t.eval (0 : Fin 1)).val

abbrev Children (ss : List (A⊕N)) := (i : Fin (children ss).length) → Tree (grammar G) (children ss)[i.val]

def childWord {ss : List (A⊕N)} (kids : Children G ss) : Word A :=
  spell (fun i => (kids i).eval) (body ss)

def childCons {ss : List (A⊕N)} {X : N} (kid : Tree (grammar G) X) (rest : Children G ss) :
    Children G (.inr X::ss) := fun i => Fin.cases kid rest i

theorem childWord_literals {ss : List (A⊕N)} (kids : Children G ss) (a : A) :
    childWord G (ss:=.inl a::ss) kids=FreeMonoid.of a*childWord G kids := rfl

theorem childWord_node {ss : List (A⊕N)} {X : N} (kid : Tree (grammar G) X) (rest : Children G ss) :
    childWord G (childCons G kid rest)=treeWord G kid*childWord G rest := by
  rw [childWord,body_spell_cons_right]
  rfl

def node {X : N} {rhs : List (A⊕N)} (hr : (X,rhs)∈G.rules) (hp : rhs≠[])
    (kids : Children G rhs) : Tree (grammar G) X :=
  Tree.node (shape X rhs hp) (legal_shape G hr hp) kids

theorem node_eval {X : N} {rhs : List (A⊕N)} (hr : (X,rhs)∈G.rules) (hp : rhs≠[])
    (kids : Children G rhs) : treeWord G (node G hr hp kids)=childWord G kids := rfl

theorem parse_children (hPos : PositiveRules G) {ss : List (A⊕N)} {w : List A} (p : G.Parse ss w) :
    ∃ kids : Children G ss, childWord G kids=FreeMonoid.ofList w := by
  induction p with
  | nil => exact ⟨(fun i => Fin.elim0 (show Fin 0 from i)),rfl⟩
  | @letter a ss w p ih =>
    obtain ⟨cs,he⟩ := ih
    exact ⟨cs,by rw [childWord_literals (ss:=ss),he]; rfl⟩
  | @step X rhs rest u v hr p q ihp ihq =>
    obtain ⟨kids,hWord⟩ := ihp
    obtain ⟨rest',hRest⟩ := ihq
    let t := node G hr (hPos (X,rhs) hr) kids
    refine ⟨childCons G t rest',?_⟩
    rw [childWord_node,node_eval,hWord,hRest,FreeMonoid.ofList_append]

theorem parse_tree (hPos : PositiveRules G) {X : N} {w : List A} (p : G.Parse [.inr X] w) :
    ∃ t : Tree (grammar G) X, treeWord G t=FreeMonoid.ofList w := by
  obtain ⟨kids,he⟩ := parse_children G hPos p
  let i : Fin (children [(Sum.inr X : A⊕N)]).length := (0 : Fin 1)
  refine ⟨kids i,?_⟩
  change treeWord G (kids i)*1=ofList w at he
  simpa only [mul_one] using he

theorem tree_parse {X : N} (tree : Tree (grammar G) X) :
    G.Parse [.inr X] (treeWord G tree).toList := by
  induction tree with
  | @node X r hr kids ih =>
    obtain ⟨rhs,hp,hG,rfl⟩ := hr
    let K : Children G rhs := kids
    have assemble (ss : List (A⊕N)) (ks : Children G ss)
        (hs : ∀ i, G.Parse [.inr (children ss)[i.val]] (treeWord G (ks i)).toList) :
        G.Parse ss (childWord G ks).toList := by
      induction ss with
      | nil => exact .nil
      | cons a ss ih' =>
        cases a with
        | inl a =>
          rw [childWord_literals (ss:=ss) G ks a,FreeMonoid.toList_mul]
          exact .letter (ih' ks hs)
        | inr x =>
          let childrenRest : Children G ss := fun i => ks i.succ
          let j : Fin (children (.inr x::ss)).length := (0 : Fin ((children ss).length+1))
          have hK : ks=childCons G (ss:=ss) (ks j) childrenRest := by
            funext i
            refine Fin.cases ?_ ?_ i
            · rfl
            · intro j; rfl
          rw [hK,childWord_node,FreeMonoid.toList_mul]
          exact (hs j).append (ih' childrenRest (fun i => hs i.succ))
    have hBody := assemble rhs K ih
    exact OriginalThickness.parse_singleton hG hBody

theorem lang_eq {start : N} (hInit : G.initial={start}) (hPos : PositiveRules G) :
    {w : Word A | ∃ p : Tree (grammar G) start, treeWord G p=w}=G.lang := by
  ext w
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨start,by rw [hInit]; exact Finset.mem_singleton_self _,_,tree_parse G p,FreeMonoid.ofList_toList _⟩
  · rintro ⟨X,hX,u,hp,rfl⟩
    have he : X=start := Finset.mem_singleton.mp (hInit ▸ hX)
    subst X
    exact parse_tree G hPos hp

end P13.MCFG.FanOne
