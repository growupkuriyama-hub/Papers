import P13.CappedRouteMarks

/-! The manuscript measures shortest successful rule witnesses, not the
number of occurrences of a rule. Forward replay preserves the marker
for every tagged core or unary adapter and preserves the full yield. -/
namespace P13.MCFG.CappedPrivateLabels
open P13.Lower CappedRowAlignment CappedNativeChainTree
open P13.MCFG.FanOne (RuleId)
open P13.MCFG.TupleLearning.NativeLearner (OldRule)
variable {A N : Type} (G : CountedMCFG A N)

def owner : Tag G → OldRule G
  | .inl q => q
  | .inr (.inl ⟨q,_,_⟩) => q
  | .inr (.inr ⟨q,_⟩) => q

private theorem mark_at_owner (a : Tag G)
    (kids : ∀ i, Tree (compiled G) (old G ((owner G a).val.2.child i))) :
    Uses (G:=compiled G) (tagged G a).2
      ((legalCore G (owner G a).val.2 ((G.exactRules _).mp (owner G a).property)).node kids) := by
  rcases a with q | (⟨q,i,k⟩ | ⟨q,k⟩)
  · exact (headRoute G q).keep_use _ (Uses.root _ _)
  · let v := legalCore G q.val.2 ((G.exactRules _).mp q.property)
    let ck := fun j => Route.lift (compiled G) (childRoute G q j) (kids j)
    have hm : Uses (G:=compiled G) (tagged G (.inr (.inl ⟨q,i,k⟩))).2 (ck i) := by
      exact (childRoute G q i).use_tag _ (tagged G (.inr (.inl ⟨q,i,k⟩))) (by
        rw [childRoute_tags]; exact List.mem_ofFn.mpr ⟨k,rfl⟩)
    exact (headRoute G q).keep_use _ (Uses.down i hm)
  · exact (headRoute G q).use_tag _ (tagged G (.inr (.inr ⟨q,k⟩))) (by
      rw [headRoute_tags]; exact List.mem_ofFn.mpr ⟨k,rfl⟩)

theorem lift_owner_use (a : Tag G) {X : N} {t : Tree G.grammar X}
    (h : Uses (owner G a).val.2 t) :
    Uses (G:=compiled G) (tagged G a).2 (CappedCoreTreeReplay.lift (legalCore G) t) := by
  induction h with
  | root h kids => exact mark_at_owner G a _
  | @down X q h kids i _ ih =>
    let c := legalCore G q h
    change Uses _ (c.node _)
    exact c.outRoute.keep_use _ (Uses.down i ((c.inRoute i).keep_use _ ih))

theorem compiled_thickness [Fintype N] {T : ℕ}
    (hT : ThicknessLE G.grammar G.start T) :
    ThicknessLE (counted G).grammar (counted G).start T := by
  intro X p hp
  obtain ⟨a,he⟩ := hp
  let q := owner G a
  obtain ⟨t,ht,hW⟩ := hT q.val.1 q.val.2 ((G.exactRules _).mp q.property)
  let u := CappedCoreTreeReplay.lift (legalCore G) t
  have hu : u.weight ≤ T := by
    change TupleContext.totalLength u.eval ≤ T
    have hval : u.eval = t.eval := CappedCoreTreeReplay.lift_eval (legalCore G) t
    rw [hval]
    exact hW
  let witness (p : RuleId (compiled G)) :=
    ∃ u : Tree (compiled G) (old G G.start), Uses p.2 u ∧ u.weight ≤ T
  exact Eq.mp (congrArg witness he) ⟨u,lift_owner_use G a ht,hu⟩


theorem compiled_each_label [Fintype N] (h : G.UsesAllLabels) :
    (counted G).UsesAllLabels := by
  have exists_head (a : Tag G) : ∃ p, p ∈ (compiled G).rules (tagged G a).1 :=
    ⟨(tagged G a).2,a,rfl⟩
  intro X
  rcases X with X | (⟨q,i,k⟩ | ⟨q,k⟩)
  · obtain ⟨p,hp⟩ := h X
    let q : OldRule G := ⟨⟨X,p⟩,(G.exactRules _).mpr hp⟩
    by_cases hz : (headEdits p.template).length = 0
    · have he : (tagged G (.inl q)).1 = old G X := by
        change headAt G q 0 (Nat.zero_le _) = _
        simp [headAt,q,hz]
      change ∃ p, p ∈ (compiled G).rules (old G X)
      rw [←he]
      exact exists_head (.inl q)
    · let j : HeadStage G q := ⟨(headEdits p.template).length-1,by
                                change (headEdits p.template).length-1 < (headEdits p.template).length
                                omega⟩
      have he : (tagged G (.inr (.inr ⟨q,j⟩))).1 = old G X := by
        change headAt G q (j+1) (Nat.succ_le_of_lt j.isLt) = _
        have hj : j.val+1 = (headEdits q.val.2.template).length := by dsimp [j,q]; omega
        simp [headAt,hj,q]
      change ∃ p, p ∈ (compiled G).rules (old G X)
      rw [←he]
      exact exists_head (.inr (.inr ⟨q,j⟩))
  · have he : (tagged G (.inr (.inl ⟨q,i,k⟩))).1 = .inr (.inl ⟨q,i,k⟩) := by
      simp [tagged,childD,childAt,Nat.succ_ne_zero]
    exact he ▸ exists_head (.inr (.inl ⟨q,i,k⟩))
  · by_cases hz : k.val = 0
    · have he : (tagged G (.inl q)).1 = .inr (.inr ⟨q,k⟩) := by
        change headAt G q 0 (Nat.zero_le _) = _
        have hn : 0 ≠ (headEdits q.val.2.template).length := by have := k.isLt; omega
        rw [headAt,dif_neg hn]
        exact congrArg (fun j : HeadStage G q => (Sum.inr (Sum.inr ⟨q,j⟩) : Label G))
          (Fin.ext hz.symm)
      exact he ▸ exists_head (.inl q)
    · let j : HeadStage G q := ⟨k.val-1,by have := k.isLt; omega⟩
      have he : (tagged G (.inr (.inr ⟨q,j⟩))).1 = .inr (.inr ⟨q,k⟩) := by
        change headAt G q (j+1) (Nat.succ_le_of_lt j.isLt) = _
        have hj : j.val+1 = k.val := by dsimp [j]; omega
        have hn := Nat.ne_of_lt k.isLt
        simp [headAt,hj,hn]
      exact he ▸ exists_head (.inr (.inr ⟨q,j⟩))

end P13.MCFG.CappedPrivateLabels
