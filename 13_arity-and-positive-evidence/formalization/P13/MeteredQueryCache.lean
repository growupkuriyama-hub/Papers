import P13.MeteredQuerySpelling

/-! The emitter retains the evaluated rows rather than retaining a closure
that spells a right-hand side again each time a chart comparison reads it.
The returned indexed view selects from a stored list. -/
namespace P13.MCFG.QueryChart

open P11.FixedTyping P13.Lower P13.MCFG.FanOne P11.WordWork

variable {A N : Type*} [DecidableEq A]
variable (G : CountedMCFG A N) (w : Word A)

def cacheSaved {d : ℕ} (s : Saved w d) : Saved w d :=
  let rows := List.ofFn s
  fun i => rows[i.val]'(by simp [rows])

theorem cacheSaved_exact {d : ℕ} (s : Saved w d) : cacheSaved w s=s := by
  funext i
  simp [cacheSaved]

def cachedInstance (r : RuleId G.grammar) (x : Choice G w r)
    (h : CanStore G w r x) : FiniteRuleChart.Rule (Entry G w) where
  head := ⟨r.1,cacheSaved w (store w (produced G w r x) h)⟩
  inputs := List.ofFn (fun i => ⟨r.2.child i,cacheSaved w (x i)⟩)

theorem cachedInstance_exact (r : RuleId G.grammar) (x : Choice G w r)
    (h : CanStore G w r x) : cachedInstance G w r x h=instanceRule G w r x h := by
  simp only [cachedInstance,instanceRule,cacheSaved_exact]

end P13.MCFG.QueryChart
