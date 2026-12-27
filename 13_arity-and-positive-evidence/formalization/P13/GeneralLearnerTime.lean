import P13.ConservativeLearner
import P13.PathPattern
import P13.MeteredPrefixOperators

/-! The update time of the conservative learner, Section 3.5 and Corollary 3.12.
The state holds the data read and the data from which the present grammar was
computed. A step tests membership in the present grammar. On rejection it stores
the data and pays for the construction from the new data. -/
namespace P13.Conservative

open P11 P11.FixedTyping P11.WordWork P13.OperatorTexts
open P13.MCFG.TupleLearning.Candidates P13.MCFG.TupleLearning.Candidates.Metered
open P13.MCFG.TupleLearning.NativeLearner P13.MCFG.TupleLearning.NativeLearner.Metered

variable {A S : Type} [DecidableEq A] [Semigroup S] [DecidableEq S]

local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList = v.toList) FreeMonoid.toList.injective.eq_iff

structure State (A : Type) where
  seen : List (Word A)
  base : List (Word A)

/-- One measured step. The construction of the grammar from given data is part of the
measured program `ordinaryRun`, so the recomputation is charged by a run on the new data. -/
def mstep (s : PosWord A →ₙ* S) {f : ℕ} (hf : 0 < f) (R : ℕ) (q : State A) (x : Word A) :
    Work (State A) :=
  (ordinaryRun s q.base hf R x).thenDo fun ok =>
    if ok then ⟨⟨x :: q.seen, q.base⟩, 1⟩
    else (ordinaryRun s (x :: q.seen) hf R x).thenDo fun _ =>
      ⟨⟨x :: q.seen, x :: q.seen⟩, mass (x :: q.seen) + 1⟩

def mrun (s : PosWord A →ₙ* S) {f : ℕ} (hf : 0 < f) (R : ℕ) (ds : List (Word A)) : State A :=
  ds.foldl (fun q x => (mstep s hf R q x).value) ⟨[], []⟩

theorem mrun_append (s : PosWord A →ₙ* S) {f : ℕ} (hf : 0 < f) (R : ℕ) (ds : List (Word A))
    (x : Word A) : mrun s hf R (ds ++ [x]) = (mstep s hf R (mrun s hf R ds) x).value := by
  simp [mrun, List.foldl_append]

/-- The measured program computes the conservative learner. -/
theorem mrun_learner (s : PosWord A →ₙ* S) {f : ℕ} (hf : 0 < f) (R : ℕ) (ds : List (Word A)) :
    run (ordinaryCode hf s R) codeLanguage (ordinaryCode hf s R ∅) ds =
      ((mrun s hf R ds).seen.toFinset, ordinaryCode hf s R (mrun s hf R ds).base.toFinset) := by
  induction ds using List.reverseRecOn with
  | nil => rfl
  | append_singleton ds x ih =>
    rw [run_append_one, ih, mrun_append]
    have h : ((ordinaryRun s (mrun s hf R ds).base hf R x).value = true) ↔
        x ∈ codeLanguage (ordinaryCode hf s R (mrun s hf R ds).base.toFinset) := by
      rw [ordinaryRun_correct, ordinaryCode_correct]
    by_cases hx : x ∈ codeLanguage (ordinaryCode hf s R (mrun s hf R ds).base.toFinset)
    · have hv := h.mpr hx
      simp only [step, hx, if_true, mstep, Work.thenDo, hv]
      exact Prod.ext (by simp) rfl
    · have hv : (ordinaryRun s (mrun s hf R ds).base hf R x).value = false := by
        rw [← Bool.not_eq_true]; exact fun h' => hx (h.mp h')
      simp only [step, hx, if_false, mstep, Work.thenDo, hv, Bool.false_eq_true]
      have e : (x :: (mrun s hf R ds).seen).toFinset =
          insert x (mrun s hf R ds).seen.toFinset := by simp
      exact Prod.ext e.symm (by rw [e])

theorem mrun_mass (s : PosWord A →ₙ* S) {f : ℕ} (hf : 0 < f) (R : ℕ) (ds : List (Word A)) :
    mass (mrun s hf R ds).seen = mass ds ∧ mass (mrun s hf R ds).base ≤ mass ds := by
  induction ds using List.reverseRecOn with
  | nil => exact ⟨rfl, le_rfl⟩
  | append_singleton ds x ih =>
    have e : mass (ds ++ [x]) = mass ds + (x.length + 1) := by simp [mass]
    have e' : ∀ l : List (Word A), mass (x :: l) = x.length + 1 + mass l := by
      intro l; simp [mass]
    rw [mrun_append, e]
    simp only [mstep, Work.thenDo]
    split_ifs
    · refine ⟨?_, ?_⟩
      · simp only [e', ih.1]; omega
      · simp only; omega
    · refine ⟨?_, ?_⟩ <;> simp only [e', ih.1] <;> omega

/-- The update time of the conservative learner is polynomial in the cost of the prefix read
and the length of the new word. -/
theorem update_time (s : PosWord A →ₙ* S) {f : ℕ} (hf : 0 < f) (R : ℕ) :
    ∃ c d : ℕ, ∀ (ds : List (Word A)) (x : Word A),
      (mstep s hf R (mrun s hf R ds) x).steps ≤ c * (mass ds + x.length + 1)^d := by
  obtain ⟨c, d, h⟩ := RuntimePolynomial.membership_polynomial f R
  refine ⟨2*c*2^d + 6, d+1, fun ds x => ?_⟩
  obtain ⟨m1, m2⟩ := mrun_mass s hf R ds
  set z := mass ds + x.length + 1 with hz
  have e : mass (x :: (mrun s hf R ds).seen) = z := by
    rw [hz, ← m1]; simp [mass]; omega
  have bound : ∀ K : List (Word A), mass K ≤ z → (ordinaryRun s K hf R x).steps ≤ c*(2*z)^d := by
    intro K hK
    refine (ordinaryRun_steps s K hf R x).trans ((h _ _).trans ?_)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have b1 := bound _ (m2.trans (by omega : mass ds ≤ z))
  have b2 := bound (x :: (mrun s hf R ds).seen) e.le
  have hz1 : 1 ≤ z := by omega
  have hp : z ≤ z^(d+1) := Nat.le_self_pow (by omega) z
  have hp' : z^d ≤ z^(d+1) := Nat.pow_le_pow_right hz1 (by omega)
  have e2 : c*(2*z)^d = c*2^d*z^d := by rw [mul_pow]; ring
  have e3 : c*2^d*z^d ≤ c*2^d*z^(d+1) := Nat.mul_le_mul_left _ hp'
  have e4 : (2*c*2^d+6)*z^(d+1) = 2*(c*2^d*z^(d+1)) + 6*z^(d+1) := by ring
  rw [e4]
  rw [e2] at b1 b2
  simp only [mstep, Work.thenDo]
  split_ifs
  · simp only; omega
  · simp only [e]; omega

end P13.Conservative
