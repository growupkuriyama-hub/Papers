import P10.ZeroProduct

namespace P10

structure SwitchFactor (G : Type*) where
  before : G
  base : G
  alternate : G
  chosen : Bool

def SwitchFactor.actual {G : Type*} (w : SwitchFactor G) : G :=
  if w.chosen then w.alternate else w.base

def SwitchFactor.eps {G : Type*} [Group G] (w : SwitchFactor G) (prefixValue : G) : G :=
  let P := prefixValue * w.before * w.base
  P * (w.base⁻¹ * w.alternate) * P⁻¹

def switchRun {G : Type*} [Group G] : G → List (SwitchFactor G) → G
  | p, [] => p
  | p, w :: ws => switchRun (p * w.before * w.actual) ws

def baselineRun {G : Type*} [Group G] : G → List (SwitchFactor G) → G
  | p, [] => p
  | p, w :: ws => baselineRun (p * w.before * w.base) ws

def orderedEps {G : Type*} [Group G] : G → List (SwitchFactor G) → List G
  | _, [] => []
  | p, w :: ws =>
    let es := orderedEps (p * w.before * w.base) ws
    if w.chosen then w.eps p :: es else es

theorem switchRun_mul_left {G : Type*} [Group G] (a p : G) (ws : List (SwitchFactor G)) :
    switchRun (a*p) ws = a * switchRun p ws := by
  induction ws generalizing p with
  | nil => rfl
  | cons w ws ih => simpa only [switchRun, mul_assoc] using (ih (p * w.before * w.actual))

theorem eps_mul_base {G : Type*} [Group G] (p : G) (w : SwitchFactor G) :
    w.eps p * (p * w.before * w.base) = p * w.before * w.alternate := by
  simp [SwitchFactor.eps, mul_assoc]

theorem ordered_switch_formula {G : Type*} [Group G] (p : G) (ws : List (SwitchFactor G)) :
    switchRun p ws = (orderedEps p ws).prod * baselineRun p ws := by
  induction ws generalizing p with
  | nil => simp [switchRun, orderedEps, baselineRun]
  | cons w ws ih =>
    by_cases h : w.chosen = true
    · simp only [switchRun, SwitchFactor.actual, h, if_true, orderedEps, baselineRun,
        List.prod_cons]
      rw [← eps_mul_base p w, switchRun_mul_left, ih]
      simp only [mul_assoc]
    · simp only [switchRun, SwitchFactor.actual, h, if_false, orderedEps, baselineRun]
      exact ih _

theorem conjugated_switches {G : Type*} [Group G] (p z : G)
    (ws : List (SwitchFactor G)) :
    switchRun p ws * z = (orderedEps p ws).prod * (baselineRun p ws * z) := by
  rw [ordered_switch_formula, mul_assoc]

theorem ordered_word_switch {G : Type*} [Group G] (n : Nat)
    (perm : Fin n ≃ Fin n) (psi : Fin n → G → G)
    (g v v' : Fin n → G) (chosen : Fin n → Bool) (last : G) :
    let factors := List.ofFn fun j : Fin n =>
      (⟨g j, psi j (v (perm j)), psi j (v' (perm j)), chosen (perm j)⟩ :
        SwitchFactor G)
    switchRun 1 factors * last =
      (orderedEps 1 factors).prod * (baselineRun 1 factors * last) := by
  dsimp only
  exact conjugated_switches _ _ _

end P10
