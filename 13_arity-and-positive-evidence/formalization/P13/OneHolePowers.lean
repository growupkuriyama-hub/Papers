import P13.Arity

/-! The one-hole proof uses the least positive return period.
A cutoff formulation avoids treating infinity as a natural number. -/
namespace P13.OneHole
open P11.FixedTyping

variable {A S : Type*} [Semigroup S]

/-- No positive return is smaller than R. This also holds for every
R when there is no positive return period. -/
def BelowPeriod (L : Set (Word A)) (a : PosWord A) (R : ℕ) : Prop :=
  ∀ d, 0<d → d<R → ¬WordDist L a.val (a.val^(1+d))

private theorem idem_pow {M : Type*} [Monoid M] {e : M} (he : e*e=e)
    (n : ℕ) (hn : 0<n) : e^n=e := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,ih (by omega),he]

/-- Lemma 5.3: no common accepting context for two different powers
of an idempotently typed word among the first R powers. -/
theorem distinct_powers {L : Set (Word A)} (s : PosWord A →ₙ* S) (a : PosWord A)
    (hSub : SubOne L s) (idem : s a*s a=s a) {R j k : ℕ} (hR : BelowPeriod L a R)
    (hj : 0<j) (hjk : j<k) (hk : k≤R) :
    ∀ l r : Word A, ¬(l*a.val^j*r∈L ∧ l*a.val^k*r∈L) := by
  intro l r h
  let d := k-j
  have hd : 0<d := by omega
  have hdR : d<R := by omega
  have hType : extendTyping s a.val=extendTyping s (a.val^(1+d)) := by
    rw [map_pow,extendTyping_pos]
    symm
    apply idem_pow _ _ (by omega)
    exact (WithOne.coe_mul _ _).symm.trans (congrArg (fun z : S => (z : WithOne S)) idem)
  have hShare : ∃ u v, u*a.val*v∈L ∧ u*a.val^(1+d)*v∈L := by
    refine ⟨l*a.val^(j-1),r,?_⟩
    constructor
    · rw [mul_assoc l (a.val^(j-1)) a.val,←pow_succ,show j-1+1=j by omega]
      exact h.1
    · rw [mul_assoc l (a.val^(j-1)) (a.val^(1+d)),←pow_add,show j-1+(1+d)=k by omega]
      exact h.2
  exact hR d hd hdR ((wordSubst_extendTyping hSub) hType hShare)


/-- The least positive distributional return, with top if there is
no return. This is rho_L(a), not a period of a syntactic word. -/
noncomputable def period (L : Set (Word A)) (a : PosWord A) : WithTop ℕ := by
  classical
  exact if h : ∃ d, 0<d ∧ WordDist L a.val (a.val^(1+d))
    then (Nat.find h : ℕ) else ⊤

theorem belowPeriod_iff (L : Set (Word A)) (a : PosWord A) (R : ℕ) :
    BelowPeriod L a R ↔ (R : WithTop ℕ) ≤ period L a := by
  classical
  unfold period
  split
  · rename_i h
    change BelowPeriod L a R ↔ (WithTop.some R) ≤ WithTop.some (Nat.find h)
    rw [WithTop.coe_le_coe]
    constructor
    · intro hb
      by_contra hle
      exact hb _ (Nat.find_spec h).1 (by omega) (Nat.find_spec h).2
    · intro hp d hd hr hD
      exact (not_lt_of_ge (hp.trans (Nat.find_min' h ⟨hd,hD⟩))) hr
  · rename_i h
    exact ⟨fun _ => le_top, fun _ d hd _ he => h ⟨d,hd,he⟩⟩

theorem distinct_powers_of_le_period {L : Set (Word A)} (s : PosWord A →ₙ* S) (a : PosWord A)
    (hSub : SubOne L s) (idem : s a*s a=s a) {R j k : ℕ}
    (hR : (R : WithTop ℕ)≤period L a) (hj : 0<j) (hjk : j<k) (hk : k≤R) :
    ∀ l r : Word A, ¬(l*a.val^j*r∈L ∧ l*a.val^k*r∈L) :=
  distinct_powers s a hSub idem ((belowPeriod_iff L a R).mpr hR) hj hjk hk

end P13.OneHole
