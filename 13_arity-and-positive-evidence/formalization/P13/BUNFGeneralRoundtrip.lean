import P13.OriginalRuleUseTools

/-! The four BUNF table rows are actual CFG productions. Conversion
does not add or remove terminal spellings, including epsilon. -/
namespace P13.BUNFGeneral
open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG

variable {A N : Type*} [DecidableEq A] [DecidableEq N] (R : RuleTable N A)

def asGeneral : GeneralCFG N A :=
  ⟨R.initial,
    ((R.empty.image (fun X => (X,[]))) ∪
      (R.letter.image (fun p => (p.1,[Sum.inl p.2]))) ∪
      (R.unit.image (fun p => (p.1,[Sum.inr p.2])))) ∪
      (R.pair.image (fun p => (p.1,[Sum.inr p.2.1,Sum.inr p.2.2])))⟩

theorem emit_empty {X} (h : R.raw.empty X) :
    (X,[])∈(asGeneral R).rules :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)))

theorem emit_leaf {X a} (h : R.raw.terminal X a) :
    (X,[Sum.inl a])∈(asGeneral R).rules :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)))

theorem emit_unit {X Y} (h : R.raw.single X Y) :
    (X,[Sum.inr Y])∈(asGeneral R).rules :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))

theorem emit_pair {X Y Z} (h : R.raw.pair X Y Z) :
    (X,[Sum.inr Y,Sum.inr Z])∈(asGeneral R).rules :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

theorem forward {X} (p : R.raw.Parse X) :
    (asGeneral R).Parse [Sum.inr X] p.yield := by
  induction p with
  | empty h => exact P13.OriginalThickness.parse_singleton (emit_empty R h) .nil
  | leaf h => exact P13.OriginalThickness.parse_singleton (emit_leaf R h) (.letter .nil)
  | unit h _ ih => exact P13.OriginalThickness.parse_singleton (emit_unit R h) ih
  | fork h _ _ ihL ihR => exact P13.OriginalThickness.parse_singleton (emit_pair R h) (ihL.append ihR)

inductive Forest : List (A⊕N)→List A→Prop
  | nil : Forest [] []
  | letter {a ss u} : Forest ss u→Forest (Sum.inl a::ss) (a::u)
  | child {X ss u} (p : R.raw.Parse X) : Forest ss u→Forest (Sum.inr X::ss) (p.yield++u)

theorem restore_rhs {X rhs w} (h : (X,rhs)∈(asGeneral R).rules) (hp : Forest R rhs w) :
    ∃ p : R.raw.Parse X,p.yield=w := by
  unfold asGeneral at h
  rcases Finset.mem_union.mp h with h|h
  · rcases Finset.mem_union.mp h with h|h
    · rcases Finset.mem_union.mp h with h|h
      · obtain ⟨Y,hY,he⟩ := Finset.mem_image.mp h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        cases hp
        exact ⟨.empty hY,rfl⟩
      · obtain ⟨⟨Y,b⟩,hY,he⟩ := Finset.mem_image.mp h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        cases hp with
        | letter hR => cases hR; exact ⟨.leaf hY,rfl⟩
    · obtain ⟨⟨Y,Z⟩,hY,he⟩ := Finset.mem_image.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      cases hp with
      | child p hR => cases hR; exact ⟨.unit hY p,List.append_nil _ |>.symm⟩
  · obtain ⟨⟨Y,Z,U⟩,hY,he⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    cases hp with
    | child p hR =>
      cases hR with
      | child q hEnd =>
        cases hEnd
        exact ⟨.fork hY p q,by simp [Parse.yield]⟩

theorem reverse_forest {ss w} (h : (asGeneral R).Parse ss w) : Forest R ss w := by
  induction h with
  | nil => exact .nil
  | letter h ih => exact .letter ih
  | step h _ _ ihL ihR =>
    obtain ⟨p,rfl⟩ := restore_rhs R h ihL
    exact .child p ihR

theorem general_lang : (asGeneral R).lang=R.raw.lang := by
  ext w
  constructor
  · rintro ⟨X,hX,u,hu,rfl⟩
    have hp := reverse_forest R hu
    cases hp with
    | child p hR =>
      cases hR
      exact ⟨X,hX,p,by simp⟩
  · rintro ⟨X,hX,p,rfl⟩
    exact ⟨X,hX,p.yield,forward R p,rfl⟩

end P13.BUNFGeneral
