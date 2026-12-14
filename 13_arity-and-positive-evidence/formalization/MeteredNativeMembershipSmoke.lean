import P13.MeteredNativeMembership

open P13 P13.MCFG P13.Lower P13.MCFG.FanOne P11.FixedTyping

namespace MeteredNativeMembershipSmoke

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


def roster : List (FanOne.RuleId grammar) := [rootID,leafID]

-- Repeated empty and nonempty inventory values are deliberately deduplicated.
#guard (QueryChart.query counted (FreeMonoid.ofList [false,false,true]) roster 2).value
#guard !(QueryChart.query counted (FreeMonoid.ofList [false,true,false]) roster 2).value
#guard !(QueryChart.query counted 1 roster 2).value
#guard (QueryChart.queryWithEmpty counted 1 roster 2 true).value
#guard !(QueryChart.queryWithEmpty counted 1 roster 2 false).value
#guard 1 < (QueryChart.query counted (FreeMonoid.ofList [false,false,true]) roster 2).steps

#check @QueryChart.query_correct
#check @QueryChart.query_meter

end MeteredNativeMembershipSmoke
