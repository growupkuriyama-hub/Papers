import P13.MarkedThicknessForward

/-! Restore an actual native tree from a weighted derivation,
and compute the exact least positive-rule thickness by taking
the maximum of the marked start costs. No words are enumerated. -/
namespace P13.MCFG.MarkedThickness
open P13.Lower P13.MCFG.FanOne
open scoped BigOperators

variable {A N : Type*} {n : ℕ} (G : CountedMCFG A N)
variable (e : (N×Bool) ≃ Fin n) (q : RuleId G.grammar)
variable [DecidableEq (RuleId G.grammar)]

def Restored (v : ℕ) (xb : N×Bool) : Prop :=
  ∃ t : Tree G.grammar xb.1, t.weight=v ∧ (xb.2=true → Uses q.2 t)

theorem weighted_restore {z : Fin n} (u : WTree G e q z) :
    Restored G q (WeightedDerivation.Tree.cost _ u) (e.symm z) := by
  induction u with
  | node r hr kids ih =>
    obtain ⟨p,hp,m,hM,rfl⟩ := (emitted_exact G e q).mp hr
    obtain ⟨X,p⟩ := p
    have hRoot : e.symm (record G e ⟨X,p⟩ m).head=(X,parent m) := e.symm_apply_apply _
    rw [hRoot]
    unfold Restored
    let castFin := finCongr (child_len G e ⟨X,p⟩ m).symm
    have build (i : Fin p.rank) :
        ∃ t : Tree G.grammar (p.child i),
          t.weight = WeightedDerivation.Tree.cost _ (kids (castFin i)) ∧
            (mark m i=true → Uses q.2 t) := by
      have hC := ih (castFin i)
      have he : e.symm ((record G e ⟨X,p⟩ m).child.get (castFin i))=(p.child i,mark m i) := by
        rw [show castFin i = Fin.cast (child_len G e ⟨X,p⟩ m).symm i from rfl]
        rw [child_at,e.symm_apply_apply]
      rw [he] at hC
      exact hC
    choose ts hTs using build
    have hLegal := (G.exactRules ⟨X,p⟩).mp hp
    refine ⟨.node p hLegal ts,?_,?_⟩
    · rw [native_node_weight,WeightedDerivation.Tree.cost]
      change _ + (∑ i, (ts i).weight) = _ + (∑ j, WeightedDerivation.Tree.cost _ (kids j))
      rw [show (record G e ⟨X,p⟩ m).literalCost=letters (List.ofFn p.template.body).flatten from rfl]
      congr 1
      exact Fintype.sum_equiv castFin _ _ (fun i => (hTs i).1)
    · intro h
      rcases m with _ | (_|j)
      · cases h
      · have he := hM rfl
        subst q
        exact Uses.root hLegal ts
      · exact Uses.down j ((hTs j).2 (by simp [mark]))

def leastUse : WithTop ℕ :=
  (WeightedDerivation.solve (table G e q) n).get (e (G.start,true))

theorem leastUse_iff (T : ℕ) :
    leastUse G e q≤WeightedDerivation.liftCost T ↔
      ∃ t : Tree G.grammar G.start, Uses q.2 t ∧ t.weight≤T := by
  rw [leastUse,WeightedDerivation.solve_complete]
  constructor
  · rintro ⟨u,hu⟩
    have hr := weighted_restore G e q u
    rw [e.symm_apply_apply] at hr
    obtain ⟨t,he,hM⟩ := hr
    exact ⟨t,hM rfl,he.trans_le hu⟩
  · rintro ⟨t,ht,hT⟩
    obtain ⟨u,hu⟩ := marked_lift G e q ht
    exact ⟨u,hu.trans_le hT⟩

def thickness : WithTop ℕ := G.ruleTable.sup (fun q => leastUse G e q)

theorem thickness_iff (T : ℕ) :
    thickness G e≤WeightedDerivation.liftCost T ↔ ThicknessLE G.grammar G.start T := by
  rw [thickness,Finset.sup_le_iff]
  constructor
  · intro h X r hr
    exact (leastUse_iff G e ⟨X,r⟩ T).mp (h _ ((G.exactRules _).mpr hr))
  · intro h r hr
    exact (leastUse_iff G e r T).mpr (h r.1 r.2 ((G.exactRules _).mp hr))

end P13.MCFG.MarkedThickness
