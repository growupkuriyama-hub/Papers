import P10.RareRoles

namespace P10

inductive Template.VarAt {S : Signature.{0}} {X : Type} (x : X) :
    Nat → Template S X → Prop
  | here : VarAt x 0 (.var x)
  | descend {f ps n} (i : Fin (S.arity f)) : VarAt x n (ps i) → VarAt x (n+1) (.node f ps)

def Context.holeDepth {S : Signature} : Context S → Nat
  | .hole => 0
  | .step _ _ _ d => d.holeDepth+1

theorem Template.VarAt.ground_false {S : Signature.{0}} {X : Type}
    {x : X} (t : Term S) (n : Nat) : ¬ VarAt x n (ground t) := by
  induction t generalizing n with
  | node f cs ih =>
    intro h
    cases h with
    | descend i hi => exact (ih i _) hi

theorem Template.varAt_context {S : Signature.{0}} {X : Type}
    (x : X) (c : Context S) (p : Template S X) (d : Nat) :
    VarAt x d (applyContext c p) ↔
      ∃ e, VarAt x e p ∧ d = c.holeDepth + e := by
  induction c generalizing d with
  | hole => simp [Context.holeDepth, applyContext]
  | step f j side c ih =>
    constructor
    · intro hd
      cases hd with
      | @descend _ _ n i hi =>
        by_cases h : i = j
        · subst i
          obtain ⟨e,he,hh⟩ := (ih n).mp (by simpa only [dif_pos rfl] using hi)
          exact ⟨e,he,by simp [Context.holeDepth]; omega⟩
        · exact False.elim (Template.VarAt.ground_false (side i h) n (by
            simpa only [dif_neg h] using hi))
    · rintro ⟨e,he,hh⟩
      let n := c.holeDepth + e
      have hn : d = n+1 := by dsimp [n]; simp [Context.holeDepth] at hh; omega
      rw [hn]
      apply VarAt.descend j
      simpa only [dif_pos rfl] using (ih n).mpr ⟨e,he,rfl⟩

theorem Template.varAt_pair {S : Signature.{0}} {X : Type}
    (x : X) (r : Rooted2 S) (p q : Template S X) (d : Nat) :
    VarAt x d (applyPair r p q) ↔
      (∃ e, VarAt x e p ∧ d = r.leftContext.holeDepth + 1 + e) ∨
      (∃ e, VarAt x e q ∧ d = r.rightContext.holeDepth + 1 + e) := by
  constructor
  · intro hd
    cases hd with
    | @descend _ _ n i hi =>
      by_cases hl : i = r.left
      · subst i
        have hv : VarAt x n (applyContext r.leftContext p) := by
          simpa only [dif_pos rfl] using hi
        obtain ⟨e,he,hh⟩ := (varAt_context x r.leftContext p n).mp hv
        exact .inl ⟨e,he,by omega⟩
      by_cases hr : i = r.right
      · subst i
        have hv : VarAt x n (applyContext r.rightContext q) := by
          simpa only [dif_neg hl, dif_pos rfl] using hi
        obtain ⟨e,he,hh⟩ := (varAt_context x r.rightContext q n).mp hv
        exact .inr ⟨e,he,by omega⟩
      · exact False.elim (Template.VarAt.ground_false (r.side i hl hr) n (by
          simpa only [dif_neg hl,dif_neg hr] using hi))
  · rintro (⟨e,he,hd⟩ | ⟨e,he,hd⟩)
    · rw [show d = (r.leftContext.holeDepth+e)+1 by omega]
      apply VarAt.descend r.left
      simpa only [dif_pos rfl] using
        (varAt_context x r.leftContext p _).mpr ⟨e,he,rfl⟩
    · rw [show d = (r.rightContext.holeDepth+e)+1 by omega]
      apply VarAt.descend r.right
      simpa only [dif_neg (Ne.symm r.distinct),dif_pos rfl] using
        (varAt_context x r.rightContext q _).mpr ⟨e,he,rfl⟩

theorem Template.varAt_lift_subterm {S : Signature.{0}} {X : Type}
    {x : X} {p q : Template S X} {d : Nat} (hp : p ∈ q.nodeSubterms)
    (hd : VarAt x d p) : ∃ k, VarAt x (d+k) q := by
  induction q with
  | var x => simp [nodeSubterms] at hp
  | node f cs ih =>
    simp only [nodeSubterms,List.mem_cons,List.mem_flatten,List.mem_ofFn] at hp
    rcases hp with rfl | ⟨_,⟨i,rfl⟩,hi⟩
    · exact ⟨0, hd⟩
    · obtain ⟨k,hk⟩ := ih i hi
      exact ⟨k+1, VarAt.descend i hk⟩

theorem Template.varAt_var_iff {S : Signature.{0}} {X : Type}
    {x y : X} {d : Nat} : VarAt x d (Template.var y : Template S X) ↔ x=y ∧ d=0 := by
  constructor
  · intro h
    cases h
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .here

theorem Template.varAt_branch {S : Signature.{0}} {X : Type}
    (r : Rooted2 S) (x y : X) (d : Nat) :
    VarAt x d (applyPair r (.var y) (.var y)) ↔
      x = y ∧ (d = r.leftContext.holeDepth+1 ∨ d = r.rightContext.holeDepth+1) := by
  rw [varAt_pair]
  simp [varAt_var_iff, and_or_left, and_assoc]

theorem Template.varAt_spoiler {S : Signature.{0}} {X : Type}
    (r : Rooted2 S) (good bad : Term S) (x y : X) (d : Nat) :
    VarAt x d (spoil r good bad (.var y)) ↔
      x = y ∧ d = (r.leftContext.holeDepth+1) + (r.rightContext.holeDepth+1) := by
  rw [spoil,varAt_pair]
  have hground (t : Term S) (n : Nat) : ¬ VarAt x n (ground t) := VarAt.ground_false t n
  simp only [hground,false_and,exists_false,false_or,or_false,varAt_pair,varAt_var_iff]
  constructor
  · rintro ⟨a,⟨b,⟨h,rfl⟩,ha⟩,hd⟩
    exact ⟨h,by omega⟩
  · rintro ⟨h,hd⟩
    exact ⟨r.leftContext.holeDepth+1,⟨0,⟨h,rfl⟩,by omega⟩,by omega⟩

end P10
