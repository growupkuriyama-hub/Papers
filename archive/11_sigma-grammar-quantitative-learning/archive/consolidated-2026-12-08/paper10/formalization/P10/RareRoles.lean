import P10.RareMacro

namespace P10

theorem Template.applyContext_injective {S : Signature.{0}} {X : Type}
    (c : Context S) : Function.Injective (@Template.applyContext S X c) := by
  induction c with
  | hole => intro p q h; exact h
  | step f j side c ih =>
    intro p q h
    simp only [Template.applyContext] at h
    have he := Template.node.inj h
    have hf := eq_of_heq he.2
    apply ih
    simpa only [dif_pos rfl] using congrFun hf j

def Template.pairChildren {S : Signature.{0}} {X : Type} (r : Rooted2 S)
    (p q : Template S X) (i : Fin (S.arity r.symbol)) : Template S X :=
  if hp : i = r.left then Template.applyContext r.leftContext p
  else if hq : i = r.right then Template.applyContext r.rightContext q
  else Template.ground (r.side i hp hq)

theorem Template.pair_as_node {S : Signature.{0}} {X : Type} (r : Rooted2 S)
    (p q : Template S X) :
    Template.applyPair r p q = .node r.symbol (Template.pairChildren r p q) := rfl

theorem Template.rare_children_ne {S : Signature.{0}} {X : Type} (r : Rooted2 S)
    (good bad : Term S) (x : X) :
    let p := Template.var x
    let args := Template.pairChildren r p p
    let args' := Template.pairChildren r (Template.ground good)
      (Template.applyPair r p (Template.ground bad))
    args r.left ≠ args' r.left ∧ args r.right ≠ args' r.right := by
  dsimp only
  constructor
  · intro h
    have he : Template.var x = Template.ground good :=
      Template.applyContext_injective r.leftContext (by
        simpa only [Template.pairChildren,dif_pos rfl] using h)
    cases good with
    | node f cs => cases he
  · intro h
    have he : Template.var x = Template.applyPair r (.var x) (Template.ground bad) :=
      Template.applyContext_injective r.rightContext (by
        simpa only [Template.pairChildren,dif_neg (Ne.symm r.distinct),dif_pos rfl] using h)
    cases he

theorem Template.two_templates_reset {S : Signature.{0}} {X : Type}
    {f g : S.Symbol} {ps ps' : Fin (S.arity f) → Template S X}
    {ts ts' : Fin (S.arity g) → Template S X}
    (i j : Fin (S.arity f)) (hij : i ≠ j) (hi : ps i ≠ ps' i) (hj : ps j ≠ ps' j)
    (h₁ : Template.node g ts = Template.node f ps ∨ Template.node g ts = Template.node f ps')
    (h₂ : Template.node g ts' = Template.node f ps ∨ Template.node g ts' = Template.node f ps')
    (k : Fin (S.arity g)) (hk : ∀ l, l ≠ k → ts l = ts' l) :
    ts k = ts' k := by
  rcases h₁ with h₁ | h₁
  · rcases h₂ with h₂ | h₂
    · have he := eq_of_heq (Template.node.inj (h₁.trans h₂.symm)).2
      exact congrFun he k
    · cases h₁
      cases h₂
      by_cases hki : i = k
      · exact False.elim (hj (hk j (by intro e; exact hij (hki.trans e.symm))))
      · exact False.elim (hi (hk i hki))
  · rcases h₂ with h₂ | h₂
    · cases h₁
      cases h₂
      by_cases hki : i = k
      · exact False.elim (hj ((hk j (by intro e; exact hij (hki.trans e.symm))).symm))
      · exact False.elim (hi (hk i hki).symm)
    · have he := eq_of_heq (Template.node.inj (h₁.trans h₂.symm)).2
      exact congrFun he k

theorem rareMacro_resetFree_with_aux {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) (aux : Finset (Template S (Fin (n+1))))
    (haux : ∀ p ∈ aux, ∃ f ps, p = Template.node f ps) :
    ({rareMacro r seed good bad n with aux := aux} : MacroGrammar S (Fin (n+1))).compile.ResetFree := by
  let m : MacroGrammar S (Fin (n+1)) := {rareMacro r seed good bad n with aux := aux}
  apply m.compile_resetFree haux
  intro q f ps ps' j h₁ h₂ h
  cases q with
  | inr x =>
    change x.val = .node f ps at h₁
    change x.val = .node f ps' at h₂
    exact congrFun (eq_of_heq (Template.node.inj (h₁.symm.trans h₂)).2) j
  | inl x =>
    change Template.node f ps ∈ RareTemplates r seed good bad n x at h₁
    change Template.node f ps' ∈ RareTemplates r seed good bad n x at h₂
    by_cases hx : x.val = 0
    · simp only [RareTemplates,dif_pos hx,List.mem_singleton] at h₁ h₂
      exact congrFun (eq_of_heq (Template.node.inj (h₁.trans h₂.symm)).2) j
    · simp only [RareTemplates,dif_neg hx,List.mem_cons,List.not_mem_nil,or_false,
        Template.spoil,Template.pair_as_node] at h₁ h₂
      have hh := Template.rare_children_ne r good bad
        (⟨x.val-1,by have := x.isLt; omega⟩ : Fin (n+1))
      exact Template.two_templates_reset r.left r.right r.distinct hh.1 hh.2 h₁ h₂ j h

theorem rareMacro_resetFree {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) :
    (rareMacro r seed good bad n).compile.ResetFree :=
  rareMacro_resetFree_with_aux r seed good bad n _ (rareMacro_aux_nonvar r seed good bad n)

end P10
