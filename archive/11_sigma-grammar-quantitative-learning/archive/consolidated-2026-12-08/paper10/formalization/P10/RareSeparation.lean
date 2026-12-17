import P10.TemplateMeasure

namespace P10

def RareVariant {S : Signature.{0}} {X : Type} (r : Rooted2 S)
    (good bad : Term S) (x : X) (spoiled : Bool) : Template S X :=
  if spoiled then Template.spoil r good bad (.var x)
  else Template.applyPair r (.var x) (.var x)

def Rooted2.variantBudget {S : Signature} (r : Rooted2 S) (good bad : Term S) : Nat :=
  2*r.shellNodes + good.nodes + bad.nodes + 2

theorem rareVariant_occ {S : Signature.{0}} {X : Type} [DecidableEq X]
    (r : Rooted2 S) (good bad : Term S) (x y : X) (b : Bool) :
    (RareVariant r good bad y b).mass 0 (fun z => if x=z then 1 else 0) =
      if x=y then (if b then 1 else 2) else 0 := by
  cases b <;> by_cases h : x=y <;>
    simp [RareVariant,h,Template.mass_pair,Template.mass_spoil,Template.mass]

theorem rareVariant_mass_le {S : Signature.{0}} {X : Type}
    (r : Rooted2 S) (good bad : Term S) (y : X) (b : Bool) :
    (RareVariant r good bad y b).mass 1 (fun _ => 1) ≤ r.variantBudget good bad := by
  cases b <;> simp [RareVariant,Rooted2.variantBudget,Template.mass_pair,
    Template.mass_spoil,Template.mass] <;> omega

theorem rareVariant_not_proper {S : Signature.{0}} {X : Type} [DecidableEq X]
    (r : Rooted2 S) (good bad : Term S) (x y : X) (b b' : Bool) :
    RareVariant r good bad x b ∉ (RareVariant r good bad y b').properNodeSubterms := by
  intro h
  have hm := Template.proper_subset_nodeSubterms h
  have hoc := Template.mass_le_of_subterm 0 (fun z => if x=z then 1 else 0) hm
  simp only [rareVariant_occ, if_pos rfl] at hoc
  by_cases hxy : x = y
  · subst y
    by_cases he : b=b'
    · subst b'
      exact (Nat.lt_irrefl _) (Template.mass_proper_lt 1 (by decide) (fun _ => 1) h)
    · cases b <;> cases b'
      · exact he rfl
      · simp at hoc
      · have hh : Template.VarAt x (r.leftContext.holeDepth+1 +
            (r.rightContext.holeDepth+1)) (RareVariant r good bad x true) := by
          exact (Template.varAt_spoiler r good bad x x _).mpr ⟨rfl,rfl⟩
        obtain ⟨k,hk⟩ := Template.varAt_lift_subterm hm hh
        have ht := (Template.varAt_branch r x x _).mp hk
        rcases ht.2 with hl | hr <;> omega
      · exact he rfl
  · simp only [if_neg hxy] at hoc
    cases b <;> simp at hoc

theorem mem_rareTemplates_forms {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) (i : Fin (n+1)) {p : Template S (Fin (n+1))}
    (hp : p ∈ RareTemplates r seed good bad n i) :
    (i.val = 0 ∧ p = Template.ground seed) ∨
      ∃ (j : Fin (n+1)) (b : Bool), i.val = j.val+1 ∧ p = RareVariant r good bad j b := by
  by_cases h : i.val=0
  · exact .inl ⟨h,by simpa [RareTemplates,h] using hp⟩
  · simp only [RareTemplates,dif_neg h,List.mem_cons,List.not_mem_nil,or_false] at hp
    let j : Fin (n+1) := ⟨i.val-1,by have := i.isLt; omega⟩
    have hj : i.val = j.val+1 := by dsimp [j]; omega
    rcases hp with hp | hp
    · exact .inr ⟨j,false,hj,hp⟩
    · exact .inr ⟨j,true,hj,hp⟩

theorem rareTemplates_unique_level {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) {i j : Fin (n+1)} {p : Template S (Fin (n+1))}
    (hi : p ∈ RareTemplates r seed good bad n i)
    (hj : p ∈ RareTemplates r seed good bad n j) : i=j := by
  classical
  apply Fin.ext
  rcases mem_rareTemplates_forms r seed good bad n i hi with ⟨hi,rfl⟩ | ⟨x,b,hi,rfl⟩
  · rcases mem_rareTemplates_forms r seed good bad n j hj with ⟨hj,_⟩ | ⟨y,b,hj,he⟩
    · omega
    · have h := congrArg (Template.mass 0 (fun z => if y=z then 1 else 0)) he
      cases b <;> simp [Template.mass_ground,rareVariant_occ] at h
  · rcases mem_rareTemplates_forms r seed good bad n j hj with ⟨hj,he⟩ | ⟨y,c,hj,he⟩
    · have h := congrArg (Template.mass 0 (fun z => if x=z then 1 else 0)) he
      cases b <;> simp [Template.mass_ground,rareVariant_occ] at h
    · by_cases heq : x=y
      · subst y; omega
      · have h := congrArg (Template.mass 0 (fun z => if x=z then 1 else 0)) he
        cases b <;> simp [rareVariant_occ,heq] at h

theorem rareTemplates_no_proper {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) (htall : r.variantBudget good bad < seed.nodes)
    {i j : Fin (n+1)} {p q : Template S (Fin (n+1))}
    (hi : p ∈ RareTemplates r seed good bad n i)
    (hj : q ∈ RareTemplates r seed good bad n j) :
    p ∉ q.properNodeSubterms := by
  classical
  intro hp
  rcases mem_rareTemplates_forms r seed good bad n i hi with ⟨hi,rfl⟩ | ⟨x,b,hi,rfl⟩
  · rcases mem_rareTemplates_forms r seed good bad n j hj with ⟨hj,rfl⟩ | ⟨y,c,hj,rfl⟩
    · exact (Nat.lt_irrefl _) (Template.mass_proper_lt 1 (by decide) (fun _ => 1) hp)
    · have h := Template.mass_proper_lt 1 (by decide) (fun _ => 1) hp
      rw [Template.mass_ground,Nat.one_mul] at h
      exact (Nat.not_lt_of_ge (rareVariant_mass_le r good bad y c)) (htall.trans h)
  · rcases mem_rareTemplates_forms r seed good bad n j hj with ⟨hj,rfl⟩ | ⟨y,c,hj,rfl⟩
    · have h := Template.mass_le_of_subterm 0 (fun z => if x=z then 1 else 0)
        (Template.proper_subset_nodeSubterms hp)
      cases b <;> simp [Template.mass_ground,rareVariant_occ] at h
    · exact rareVariant_not_proper r good bad x y b c hp

end P10
