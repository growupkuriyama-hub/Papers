import P13.MCFGChartBounds
import P13.TupleCandidateDomain

open P13 P13.MCFG P13.Lower P13.MCFG.FanOne P11.FixedTyping

namespace NativeChartSmoke

def fan : Bool→ℕ
  | false => 1
  | true => 2

def leafRule : Shape Bool Bool fan true where
  rank := 0
  child := Fin.elim0
  template :=
    { body := fun (i : Fin 2) => [.inl (decide (i.val=1))]
      positive := by intro i; simp
      linear := by
        simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,
          List.cons_append,List.nil_append,readVars,enumerate]
        exact List.Perm.nil }

def rootRule : Shape Bool Bool fan false where
  rank := 1
  child := fun _ => true
  template :=
    { body := fun _ => [.inr ⟨(0 : Fin 1),(0 : Fin 2)⟩,.inl false,.inr ⟨(0 : Fin 1),(1 : Fin 2)⟩]
      positive := by intro i; simp
      linear := List.Perm.refl _ }

def grammar : Grammar Bool Bool where
  fan := fan
  fan_pos := by intro X; cases X <;> decide
  rules := fun
    | false => {rootRule}
    | true => {leafRule}

def rootID : FanOne.RuleId grammar := ⟨false,rootRule⟩
def leafID : FanOne.RuleId grammar := ⟨true,leafRule⟩

def ruleTable : Finset (FanOne.RuleId grammar) :=
  Finset.cons rootID {leafID} (fun h => by
    have he := congrArg Sigma.fst (Finset.mem_singleton.mp h)
    exact Bool.false_ne_true he)

def counted : CountedMCFG Bool Bool where
  grammar := grammar
  start := false
  rootFan := rfl
  ruleTable := ruleTable
  exactRules := by
    rintro ⟨X,r⟩
    cases X
    · constructor
      · intro h
        change r∈({rootRule} : Set _)
        rcases (Finset.mem_cons.mp h) with h|h
        · exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
        · exact (Bool.false_ne_true (congrArg Sigma.fst (Finset.mem_singleton.mp h))).elim
      · intro h
        change r=rootRule at h
        subst r
        exact Finset.mem_cons_self _ _
    · constructor
      · intro h
        change r∈({leafRule} : Set _)
        rcases (Finset.mem_cons.mp h) with h|h
        · exact (Bool.false_ne_true (congrArg Sigma.fst h).symm).elim
        · exact eq_of_heq (Sigma.mk.inj_iff.mp (Finset.mem_singleton.mp h)).2
      · intro h
        change r=leafRule at h
        subst r
        exact Finset.mem_cons_of_mem (Finset.mem_singleton_self _)

-- A two-component child lies on both sides of a literal at the root.
example : QueryChart.accepts counted (FreeMonoid.ofList [false,false,true])=true := by
  apply (QueryChart.correct counted _).mpr
  let leaf : Tree grammar true := .node leafRule rfl (fun i => Fin.elim0 i)
  let t : Tree grammar false := .node rootRule rfl (fun _ => leaf)
  exact ⟨t,rfl⟩
example : QueryChart.accepts counted (FreeMonoid.ofList [false,true,false])=false := by decide
example : QueryChart.acceptsWithEmpty counted 1 true=true := by decide
example : QueryChart.acceptsWithEmpty counted 1 false=false := by decide

#check @QueryChart.correct
#check @QueryChart.correctWithEmpty
#check @QueryChart.chart_pass_rule_tests
#check @TupleLearning.candidate_budget
#check @TupleLearning.Candidates.context_exact

end NativeChartSmoke
