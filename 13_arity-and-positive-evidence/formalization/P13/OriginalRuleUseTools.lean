import P13.OriginalRuleThickness

/-! Preserve a designated rule occurrence under the operations used
to wrap a positive source derivation with literal prefix/suffix. -/
namespace P13.OriginalThickness
open P11.FixedTyping

variable {N A : Type*} {G : GeneralCFG N A}

theorem parse_literals (w : List A) : G.Parse (w.map Sum.inl) w := by
  induction w with
  | nil => exact .nil
  | cons a w ih => exact .letter ih

theorem parse_singleton {X : N} {rhs : List (A⊕N)} {w : List A}
    (hr : (X,rhs)∈G.rules) (p : G.Parse rhs w) : G.Parse [.inr X] w := by
  simpa only [List.append_nil] using GeneralCFG.Parse.step hr p (GeneralCFG.Parse.nil (G:=G))

theorem Uses.append_parse {r : G.RuleName} {xs ys : List (A⊕N)} {u v : List A}
    (p : Uses G r xs u) (q : G.Parse ys v) : Uses G r (xs++ys) (u++v) := by
  induction p with
  | here hr p =>
    simpa only [List.cons_append,List.append_assoc] using Uses.here hr (p.append q)
  | letter _ ih => exact .letter ih
  | body hr ph pv ih =>
    simpa only [List.cons_append,List.append_assoc] using Uses.body hr ph (pv.append q)
  | later hr ph _ ih =>
    simpa only [List.cons_append,List.append_assoc] using Uses.later hr ph ih

theorem Uses.prepend_literals {r : G.RuleName} {xs : List (A⊕N)} {u : List A}
    (p : Uses G r xs u) (w : List A) : Uses G r (w.map Sum.inl++xs) (w++u) := by
  induction w with
  | nil => exact p
  | cons a w ih => exact .letter ih

theorem Uses.singleton_body {r : G.RuleName} {X : N} {rhs : List (A⊕N)} {w : List A}
    (hr : (X,rhs)∈G.rules) (p : Uses G r rhs w) : Uses G r [.inr X] w := by
  simpa only [List.append_nil] using Uses.body hr p (GeneralCFG.Parse.nil (G:=G))

theorem uses_at_root (r : G.RuleName) {w : List A} (p : G.Parse r.val.2 w) :
    Uses G r [.inr r.val.1] w := by
  simpa only [List.append_nil] using Uses.here (r:=r) p (GeneralCFG.Parse.nil (G:=G))

variable {N' : Type*} {J : GeneralCFG N' A}

theorem parse_map (f : N→N')
    (hRule : ∀ {X rhs}, (X,rhs)∈G.rules → (f X,rhs.map (Sum.map id f))∈J.rules)
    {ss : List (A⊕N)} {w : List A} (p : G.Parse ss w) :
    J.Parse (ss.map (Sum.map id f)) w := by
  induction p with
  | nil => exact .nil
  | letter _ ih => exact .letter ih
  | step hr _ _ ih₁ ih₂ => exact .step (hRule hr) ih₁ ih₂

theorem Uses.map (f : N→N')
    (hRule : ∀ {X rhs}, (X,rhs)∈G.rules → (f X,rhs.map (Sum.map id f))∈J.rules)
    {r : G.RuleName} {q : J.RuleName}
    (hName : q.val=(f r.val.1,r.val.2.map (Sum.map id f)))
    {ss : List (A⊕N)} {w : List A} (p : Uses G r ss w) :
    Uses J q (ss.map (Sum.map id f)) w := by
  induction p with
  | here hr he =>
    obtain ⟨⟨_,_⟩,hq⟩ := q
    cases hName
    exact Uses.here (parse_map f hRule hr) (parse_map f hRule he)
  | letter _ ih => exact .letter ih
  | body hr _ pv ih => exact .body (hRule hr) ih (parse_map f hRule pv)
  | later hr pu _ ih => exact .later (hRule hr) (parse_map f hRule pu) ih

end P13.OriginalThickness
