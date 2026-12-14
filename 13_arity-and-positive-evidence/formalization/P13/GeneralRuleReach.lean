import P13.OriginalRuleUseTools

/-! Productive siblings can always fill an untyped reaching
path. Marking remains attached to the chosen original rule. -/
namespace P13.OriginalThickness
open P11.FixedTyping

variable {A N : Type*} {G : GeneralCFG N A}

def Productive (G : GeneralCFG N A) : Prop :=
  ∀ X,∃ w,G.Parse [.inr X] w

theorem Productive.list_parse (h : Productive G) (ss : List (A⊕N)) : ∃ w,G.Parse ss w := by
  induction ss with
  | nil => exact ⟨[],.nil⟩
  | cons x xs ih =>
    obtain ⟨w,hw⟩ := ih
    cases x with
    | inl a => exact ⟨a::w,.letter hw⟩
    | inr X =>
      obtain ⟨u,hu⟩ := h X
      exact ⟨u++w,hu.append hw⟩

theorem Uses.to_parse {r : G.RuleName} {ss w} (h : Uses G r ss w) : G.Parse ss w := by
  induction h with
  | here hp hR => exact .step r.property hp hR
  | letter _ ih => exact .letter ih
  | body he _ hR ih => exact .step he ih hR
  | later he hL _ ih => exact .step he hL ih

theorem Uses.prepend_parse {r : G.RuleName} {xs ys : List (A⊕N)} {u v : List A}
    (p : G.Parse xs u) (q : Uses G r ys v) : Uses G r (xs++ys) (u++v) := by
  induction p with
  | nil => exact q
  | letter _ ih => exact .letter ih
  | step he h _ _ ih =>
    simpa only [List.cons_append,List.append_assoc] using Uses.later he h ih

def Edge (G : GeneralCFG N A) (X Y : N) : Prop :=
  ∃ rhs,(X,rhs)∈G.rules ∧ Sum.inr Y∈rhs

inductive Access (G : GeneralCFG N A) : N→N→Prop
  | refl (X) : Access G X X
  | step {X Y Z} : Edge G X Y → Access G Y Z → Access G X Z

theorem Access.trans {X Y Z} (h : Access G X Y) (h' : Access G Y Z) : Access G X Z := by
  induction h with
  | refl => exact h'
  | step he _ ih => exact .step he (ih h')

theorem Edge.lift_used (P : Productive G) {X Y} (h : Edge G X Y) (r : G.RuleName)
    (p : ∃ w,Uses G r [.inr Y] w) : ∃ w,Uses G r [.inr X] w := by
  obtain ⟨rhs,hR,hM⟩ := h
  obtain ⟨l,u,rfl⟩ := List.append_of_mem hM
  obtain ⟨v,hV⟩ := P.list_parse l
  obtain ⟨w,hW⟩ := P.list_parse u
  obtain ⟨z,hZ⟩ := p
  exact ⟨v++(z++w),Uses.singleton_body hR ((hZ.append_parse hW).prepend_parse hV)⟩

theorem Access.lift_used (P : Productive G) {X Y} (h : Access G X Y) (r : G.RuleName)
    (p : ∃ w,Uses G r [.inr Y] w) : ∃ w,Uses G r [.inr X] w := by
  induction h with
  | refl => exact p
  | step he _ ih => exact he.lift_used P r (ih p)

theorem productive_access_marks (P : Productive G) {X}
    (hAccess : ∀ Y,Access G X Y) (r : G.RuleName) :
    ∃ w, Uses G r [.inr X] w := by
  obtain ⟨w,hw⟩ := P.list_parse r.val.2
  exact (hAccess r.val.1).lift_used P r ⟨w,uses_at_root r hw⟩

end P13.OriginalThickness
