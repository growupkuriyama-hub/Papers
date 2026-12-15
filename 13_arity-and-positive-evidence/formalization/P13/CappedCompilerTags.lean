import P13.CappedCompiledGrammar

/-! Incoming rule tags at private stages are forced. In particular, a
different source rule cannot attach its adapter to the same private
label, even if its literal edit program happens to be identical. -/
namespace P13.MCFG.CappedPrivateLabels

open P13.Lower CappedRowAlignment
open P13.MCFG.TupleLearning.NativeLearner (OldRule)
variable {A N : Type} (G : CountedMCFG A N)

private theorem parent_child (q : OldRule G) (i : ChildPosition G q) (k : ChildStage G q i) :
    (tagged G (.inr (.inl ⟨q,i,k⟩))).1 = .inr (.inl ⟨q,i,k⟩) := by
  simp only [tagged,childD,childAt,dif_neg (Nat.succ_ne_zero _)]
  rfl

theorem incoming_private_child (t : Tag G) (q : OldRule G) (i : ChildPosition G q)
    (k : ChildStage G q i)
    (h : (tagged G t).1 = .inr (.inl ⟨q,i,k⟩)) :
    t = .inr (.inl ⟨q,i,k⟩) := by
  rcases t with c | (⟨u,j,v⟩ | ⟨u,v⟩)
  · simp [tagged,headD,headAt,old] at h
    split at h
    · contradiction
    · cases Sum.inr.inj h
  · rw [parent_child] at h
    exact congrArg (fun b : ChildLabel G => (.inr (.inl b) : Tag G))
      (Sum.inl.inj (Sum.inr.inj h))
  · simp [tagged,headD,headAt,old] at h
    split at h
    · contradiction
    · cases Sum.inr.inj h

private theorem parent_core (q : OldRule G) :
    (tagged G (.inl q)).1 = headAt G q 0 (Nat.zero_le _) := rfl

private theorem parent_head (q : OldRule G) (k : HeadStage G q) :
    (tagged G (.inr (.inr ⟨q,k⟩))).1 =
      headAt G q (k+1) (Nat.succ_le_of_lt k.isLt) := rfl

theorem incoming_private_head (t : Tag G) (q : OldRule G) (k : HeadStage G q)
    (h : (tagged G t).1 = .inr (.inr ⟨q,k⟩)) :
    (k.val = 0 ∧ t = .inl q) ∨
      ∃ j : HeadStage G q, j.val+1 = k.val ∧ t = .inr (.inr ⟨q,j⟩) := by
  rcases t with u | (⟨u,j,v⟩ | ⟨u,v⟩)
  · rw [parent_core,headAt] at h
    split at h
    · contradiction
    · have hh := Sum.inr.inj (Sum.inr.inj h)
      have hu : u = q := congrArg Sigma.fst hh
      subst u
      have hk := congrArg (fun x : HeadLabel G => x.2.val) hh
      exact .inl ⟨hk.symm,rfl⟩
  · rw [parent_child] at h
    cases Sum.inr.inj h
  · rw [parent_head,headAt] at h
    split at h
    · contradiction
    · have hh := Sum.inr.inj (Sum.inr.inj h)
      have hu : u = q := congrArg Sigma.fst hh
      subst u
      have hk := congrArg (fun x : HeadLabel G => x.2.val) hh
      exact .inr ⟨v,hk,rfl⟩


theorem incoming_old (t : Tag G) (X : N)
    (h : (tagged G t).1 = old G X) :
    (∃ q : OldRule G, q.val.1 = X ∧ headEdits q.val.2.template = [] ∧ t = .inl q) ∨
      ∃ (q : OldRule G) (i : HeadStage G q), q.val.1 = X ∧
        i.val+1 = (headEdits q.val.2.template).length ∧ t = .inr (.inr ⟨q,i⟩) := by
  rcases t with q | (⟨q,i,k⟩ | ⟨q,k⟩)
  · rw [parent_core,headAt] at h
    split at h
    · rename_i he
      exact .inl ⟨q,Sum.inl.inj h,List.length_eq_zero_iff.mp he.symm,rfl⟩
    · contradiction
  · rw [parent_child] at h
    contradiction
  · rw [parent_head,headAt] at h
    split at h
    · rename_i he
      exact .inr ⟨q,k,Sum.inl.inj h,he,rfl⟩
    · contradiction

end P13.MCFG.CappedPrivateLabels
