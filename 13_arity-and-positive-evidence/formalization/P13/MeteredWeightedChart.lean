import P13.MeteredQueryEquality

/-! The executable chart can use a word-bearing comparator rather
than one whole-mark comparison per unit. It takes the same branches,
and its debit is bounded by the audited chart debit scaled by the
proved uniform comparator cost. -/
namespace P13.FiniteRuleChart.Weighted

open P11.WordWork
variable {X : Type*} [DecidableEq X]
variable (cmp : X→X→Work Bool)
variable (he : ∀ x y,(cmp x y).value=true ↔ x=y)

def scan (D : List X) (x : X) : Work Bool := mem cmp x D
def check (D : List X) (xs : List X) : Work Bool := all (scan cmp D) xs

def put (D : List X) (x : X) : Work (List X) :=
  let h := scan cmp D x
  ⟨if h.value then D else x::D,h.steps+1⟩

def pass (old : List X) : List X → List (Rule X) → Work (List X)
  | D,[] => ⟨D,1⟩
  | D,r::rs =>
    let h := check cmp old r.inputs
    let q := if h.value then put cmp D r.head else ⟨D,1⟩
    let t := pass old q.value rs
    ⟨t.value,h.steps+q.steps+t.steps+1⟩

def run (rules : List (Rule X)) : ℕ→Work (List X)
  | 0 => ⟨[],1⟩
  | n+1 =>
    let prev := run rules n
    let z := pass cmp prev.value prev.value rules
    ⟨z.value,prev.steps+z.steps+1⟩

include he in
theorem scan_value (D : List X) (x : X) : (scan cmp D x).value=(Metered.scan D x).value :=
  Bool.eq_iff_iff.mpr ((mem_spec cmp he x D).trans (Metered.scan_exact D x).symm)

include he in
theorem check_value (D I : List X) : (check cmp D I).value=(Metered.checkInputs D I).value := by
  apply Bool.eq_iff_iff.mpr
  rw [check,all_spec,Metered.check_exact]
  simp only [scan_value cmp he,Metered.scan_exact]

include he in
theorem put_value (D : List X) (x : X) : (put cmp D x).value=(Metered.insertMarked D x).value := by
  simp only [put,Metered.insertMarked,scan_value cmp he]

include he in
theorem pass_value (old D : List X) (rs : List (Rule X)) :
    (pass cmp old D rs).value=(Metered.pass old D rs).value := by
  induction rs generalizing D with
  | nil => rfl
  | cons r rs ih =>
    simp only [pass,Metered.pass,check_value cmp he]
    by_cases h : (Metered.checkInputs old r.inputs).value=true <;>
      simp [h,ih,put_value cmp he]

include he in
theorem run_value (rs : List (Rule X)) (n : ℕ) : (run cmp rs n).value=(Metered.runList rs n).value := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run,Metered.runList,ih,pass_value cmp he]

theorem scan_scale (D : List X) (x : X) (K : ℕ) (hk : ∀ x y,(cmp x y).steps≤K) :
    (scan cmp D x).steps≤(Metered.scan D x).steps*(K+1) := by
  have h := any_steps (cmp x) D K (fun y _ => hk x y)
  rw [Metered.scan_charge,Nat.add_mul,Nat.one_mul]
  exact h.trans (by omega)

theorem check_scale (D I : List X) (K : ℕ) (hk : ∀ x y,(cmp x y).steps≤K) :
    (check cmp D I).steps≤(Metered.checkInputs D I).steps*(K+1) := by
  induction I with
  | nil => simp [check,all,Metered.checkInputs]
  | cons x xs ih =>
    have h := scan_scale cmp D x K hk
    simp only [check,all,both,Metered.checkInputs,Nat.add_mul] at ih ⊢
    omega

theorem put_scale (D : List X) (x : X) (K : ℕ) (hk : ∀ x y,(cmp x y).steps≤K) :
    (put cmp D x).steps≤(Metered.insertMarked D x).steps*(K+1) := by
  have h := scan_scale cmp D x K hk
  simp only [put,Metered.insertMarked,Nat.add_mul]
  omega

include he in
theorem pass_scale (old D : List X) (rs : List (Rule X)) (K : ℕ)
    (hk : ∀ x y,(cmp x y).steps≤K) :
    (pass cmp old D rs).steps≤(Metered.pass old D rs).steps*(K+1) := by
  induction rs generalizing D with
  | nil => simp [pass,Metered.pass]
  | cons r rs ih =>
    have h := check_scale cmp old r.inputs K hk
    simp only [pass,Metered.pass,check_value cmp he,Nat.add_mul]
    by_cases hB : (Metered.checkInputs old r.inputs).value=true
    · have hP := put_scale cmp D r.head K hk
      have hR := ih (Metered.insertMarked D r.head).value
      simp only [if_pos hB,put_value cmp he]
      omega
    · have hR := ih D
      simp only [if_neg hB]
      omega

include he in
theorem run_scale (rs : List (Rule X)) (n K : ℕ) (hk : ∀ x y,(cmp x y).steps≤K) :
    (run cmp rs n).steps≤(Metered.runList rs n).steps*(K+1) := by
  induction n with
  | zero => simp [run,Metered.runList]
  | succ n ih =>
    let z := (Metered.runList rs n).value
    have h := pass_scale cmp he z z rs K hk
    dsimp only [z] at h
    simp only [run,Metered.runList,run_value cmp he,Nat.add_mul]
    omega

end P13.FiniteRuleChart.Weighted
