import P13.CountedMCFGSize

/-! Trim a finite MCFG by successful rule occurrences, not by
reachability alone. Local positive parse trees are lifted without
changing the tuple that they generate. -/
namespace P13.MCFG.Successful
open P11.FixedTyping P13.Lower P13.MCFG.FanOne

variable {A N : Type*} (G : CountedMCFG A N)

def LiveRule {X : N} (r : Shape A N G.grammar.fan X) : Prop :=
  ∃ t : Tree G.grammar G.start, MCFG.Uses r t

def LiveLabel (X : N) : Prop :=
  ∃ r : Shape A N G.grammar.fan X, LiveRule G r

abbrev Retained := {X : N // LiveLabel G X}

private theorem uses_legal {X Y : N} {r : Shape A N G.grammar.fan X}
    {t : Tree G.grammar Y} (h : MCFG.Uses r t) : r∈G.grammar.rules X := by
  induction h with
  | root h kids => exact h
  | down _ _ ih => exact ih

theorem LiveRule.legal {X : N} {r : Shape A N G.grammar.fan X}
    (h : LiveRule G r) : r∈G.grammar.rules X := by
  obtain ⟨t,ht⟩ := h
  exact uses_legal G ht

private theorem used_node {X Y : N} {r : Shape A N G.grammar.fan X}
    {t : Tree G.grammar Y} (h : MCFG.Uses r t) :
    ∃ (hr : r∈G.grammar.rules X) (kids : (i : Fin r.rank) → Tree G.grammar (r.child i)),
      ∀ Z (q : Shape A N G.grammar.fan Z), MCFG.Uses q (.node r hr kids) → MCFG.Uses q t := by
  induction h with
  | root h kids => exact ⟨h,kids,fun _ _ ht => ht⟩
  | down i h ih =>
    obtain ⟨hr,kids,hKids⟩ := ih
    exact ⟨hr,kids,fun Z q hq => .down i (hKids Z q hq)⟩

theorem LiveRule.child {X : N} {r : Shape A N G.grammar.fan X}
    (h : LiveRule G r) (i : Fin r.rank) : LiveLabel G (r.child i) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨hr,kids,hLocal⟩ := used_node G ht
  cases hh : kids i with
  | node r' hr' k =>
    exact ⟨r',t,hLocal _ _ (.down i (hh ▸ (show MCFG.Uses r' (.node r' hr' k) from .root hr' k)))⟩

theorem live_start (t : Tree G.grammar G.start) : LiveLabel G G.start := by
  cases t with
  | node r hr kids => exact ⟨r,_,.root hr kids⟩

def shape {X : N} (r : Shape A N G.grammar.fan X) (hr : LiveRule G r) :
    Shape A (Retained G) (fun X => G.grammar.fan X.val) ⟨X,⟨r,hr⟩⟩ where
  rank := r.rank
  child i := ⟨r.child i,LiveRule.child G hr i⟩
  template := r.template

def grammar : Grammar A (Retained G) where
  fan X := G.grammar.fan X.val
  fan_pos X := G.grammar.fan_pos X.val
  rules X := {r | ∃ (q : Shape A N G.grammar.fan X.val) (hq : LiveRule G q), r=shape G q hq}

theorem shape_legal {X : N} (r : Shape A N G.grammar.fan X) (hr : LiveRule G r) :
    shape G r hr∈(grammar G).rules ⟨X,⟨r,hr⟩⟩ := ⟨r,hr,rfl⟩

theorem good (h : G.grammar.Good) : (grammar G).Good := by
  intro X r hR
  obtain ⟨q,hq,rfl⟩ := hR
  exact h X.val q (LiveRule.legal G hq)

def AllUsed {X : N} (t : Tree G.grammar X) : Prop :=
  ∀ Y (r : Shape A N G.grammar.fan Y), MCFG.Uses r t → LiveRule G r

theorem AllUsed.of_root (t : Tree G.grammar G.start) : AllUsed G t :=
  fun _ _ h => ⟨t,h⟩

private theorem used_head {X : N} {t : Tree G.grammar X} (ht : AllUsed G t) :
    LiveLabel G X := by
  cases t with
  | node r hr kids => exact ⟨r,ht X r (.root hr kids)⟩

def lift : {X : N} → (t : Tree G.grammar X) → (ht : AllUsed G t) →
    Tree (grammar G) ⟨X,used_head G ht⟩
  | _, .node r hr kids, ht =>
    let hLive := ht _ r (.root hr kids)
    .node (shape G r hLive) (shape_legal G r hLive)
      (fun i => lift (kids i) (fun _ q hq => ht _ q (.down i hq)))

theorem lift_eval {X : N} (t : Tree G.grammar X) (ht : AllUsed G t) :
    (lift G t ht).eval=t.eval := by
  induction t with
  | node r hr kids ih =>
    change r.template.eval (fun i => (lift G (kids i) _).eval)=r.template.eval (fun i => (kids i).eval)
    exact congrArg r.template.eval (funext (fun i => ih i _))

theorem lift_uses {X Y : N} {r : Shape A N G.grammar.fan X}
    (hr : LiveRule G r) {t : Tree G.grammar Y} (atRule : MCFG.Uses r t) (ht : AllUsed G t) :
    MCFG.Uses (shape G r hr) (lift G t ht) := by
  induction atRule with
  | root h kids => exact .root (shape_legal G r hr) _
  | down i _ ih => exact .down i (ih _)

theorem lower_tree {X : Retained G} (t : Tree (grammar G) X) :
    ∃ a : Tree G.grammar X.val, a.eval=t.eval := by
  induction t with
  | @node X r hr kids ih =>
    obtain ⟨q,hq,rfl⟩ := hr
    choose children he using ih
    refine ⟨.node q (LiveRule.legal G hq) children,?_⟩
    change q.template.eval (fun i => (children i).eval)=q.template.eval (fun i => (kids i).eval)
    exact congrArg q.template.eval (funext he)

end P13.MCFG.Successful
