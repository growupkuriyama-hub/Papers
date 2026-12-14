import P13.MarkedThicknessRules

/-! A chosen native rule occurrence and ordinary trees both lift
to the weighted chart, with exactly the original tuple length. -/
namespace P13.MCFG.MarkedThickness
open P13.Lower P13.MCFG.FanOne
open scoped BigOperators

variable {A N : Type*} {n : ℕ} (G : CountedMCFG A N)
variable (e : (N×Bool) ≃ Fin n) (q : RuleId G.grammar)
variable [DecidableEq (RuleId G.grammar)]

omit [DecidableEq (RuleId G.grammar)] in
theorem native_node_weight {X : N} (r : Shape A N G.grammar.fan X)
    (hr : r∈G.grammar.rules X)
    (kids : ∀ i, Tree G.grammar (r.child i)) :
    (Tree.node r hr kids).weight=
      letters (List.ofFn r.template.body).flatten + ∑ i, (kids i).weight := by
  rw [Tree.weight,Tree.node_weight,List.sum_ofFn]
  rfl

theorem unmarked_lift {X : N} (t : Tree G.grammar X) :
    ∃ u : WTree G e q (e (X,false)), WeightedDerivation.Tree.cost _ u=t.weight := by
  induction t with
  | @node X r hr kids ih =>
    choose ts hs using ih
    let r' : RuleId G.grammar := ⟨X,r⟩
    have hm : Permitted G q r' none := by intro he; cases he
    refine ⟨pack G e q r' ((G.exactRules r').mpr hr) none hm ts,?_⟩
    rw [pack_cost,native_node_weight]
    simp only [hs,record,r']

theorem marked_lift {X : N} {t : Tree G.grammar X} (h : Uses q.2 t) :
    ∃ u : WTree G e q (e (X,true)), WeightedDerivation.Tree.cost _ u=t.weight := by
  induction h with
  | root hr kids =>
    choose ts hs using (fun i => unmarked_lift G e q (kids i))
    have hm : Permitted G q q (some none) := fun _ => rfl
    refine ⟨pack G e q q ((G.exactRules q).mpr hr) (some none) hm ts,?_⟩
    rw [pack_cost,native_node_weight]
    simp only [hs,record]
  | @down X r hr kids i hU ih =>
    obtain ⟨u,hu⟩ := ih
    let r' : RuleId G.grammar := ⟨X,r⟩
    let m : Choice r.rank := some (some i)
    have hm : Permitted G q r' m := by intro he; simp [m] at he
    have hBuild (j : Fin r.rank) :
        ∃ ts : WTree G e q (e (r.child j,mark m j)),
          WeightedDerivation.Tree.cost _ ts=(kids j).weight := by
      by_cases he : j=i
      · subst j
        rw [show mark m i=true by simp [m,mark]]
        exact ⟨u,hu⟩
      · rw [show mark m j=false by simp [m,mark,he]]
        exact unmarked_lift G e q (kids j)
    choose ts hs using hBuild
    refine ⟨pack G e q r' ((G.exactRules r').mpr hr) m hm ts,?_⟩
    rw [pack_cost,native_node_weight]
    simp only [hs,record,r']

end P13.MCFG.MarkedThickness
