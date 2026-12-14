import P13.DiagnosticSupport.TransformationFibre
import Mathlib.Data.Fintype.Option

/-! The converse for the transition diagnostic: equal-size binary
codes force a collision in the finite semigroup. Passing to a common
positive idempotent power preserves both the state action on the two
states and the distinction between the literal words. -/

namespace P11.FixedTyping

open LabelledGraph

variable {A Q S : Type*} [Semigroup S]

private def binaryCode (u v : List A) : List Bool → List A
  | [] => []
  | b :: bs => (if b then v else u) ++ binaryCode u v bs

private theorem binaryCode_length {u v : List A} (h : u.length = v.length) (bs : List Bool) :
    (binaryCode u v bs).length = bs.length * u.length := by
  induction bs with
  | nil => simp [binaryCode]
  | cons b bs ih =>
    cases b <;> simp [binaryCode, ← h, ih, Nat.succ_mul, Nat.add_comm]

private theorem binaryCode_injective {u v : List A} (h : u.length = v.length)
    (hn : u ≠ v) (hnil : u ≠ []) : Function.Injective (binaryCode u v) := by
  have headCode (b : Bool) (w : List A) :
      (((if b then v else u) ++ w).take u.length) = (if b then v else u) := by
    have hlen : (if b then v else u).length = u.length := by cases b <;> simp [← h]
    rw [← hlen, List.take_append_of_le_length (Nat.le_refl _)]
    simp
  have nonemptyCode (b : Bool) : (if b then v else u) ≠ [] := by
    cases b
    · exact hnil
    · intro e
      have ev : v = [] := by simpa using e
      exact hnil (List.length_eq_zero_iff.mp (h.trans (by simp [ev])))
  intro x
  induction x with
  | nil =>
    intro y hxy
    cases y with
    | nil => rfl
    | cons b bs =>
      exact (nonemptyCode b (List.append_eq_nil_iff.mp hxy.symm).1).elim
  | cons a as ih =>
    intro y hxy
    cases y with
    | nil =>
      exact (nonemptyCode a (List.append_eq_nil_iff.mp hxy).1).elim
    | cons b bs =>
      have hh := congrArg (List.take u.length) hxy
      simp only [binaryCode, headCode] at hh
      have heq : a = b := by
        cases a <;> cases b
        · rfl
        · exact (hn hh).elim
        · exact (hn hh.symm).elim
        · rfl
      subst b
      exact congrArg (List.cons a) (ih (List.append_cancel_left hxy))

private theorem binaryCode_returns {V : Type*} {step : V → A → V}
    {p : V} {u v : List A} (hu : read step p u = p) (hv : read step p v = p)
    (bs : List Bool) : read step p (binaryCode u v bs) = p := by
  induction bs with
  | nil => rfl
  | cons b _ ih => cases b <;> simp [binaryCode, read_append, hu, hv, ih]

private theorem withOne_map_powSucc (s : PosWord A →ₙ* S) (w : PosWord A) (k : ℕ) :
    (s (w.powSucc k) : WithOne S) = (s w : WithOne S) ^ (k + 1) := by
  induction k with
  | zero => simp [PosWord.powSucc]
  | succ k ih =>
    rw [PosWord.powSucc, map_mul, WithOne.coe_mul, ih]
    exact (pow_succ _ (k+1)).symm

private theorem recover_first_power (w : PosWord A) (k : ℕ) :
    ((w.powSucc k).val.toList.take w.val.toList.length) = w.val.toList := by
  rw [PosWord.val_powSucc, pow_succ', FreeMonoid.toList_mul,
    List.take_append_of_le_length (Nat.le_refl _)]
  simp

private theorem power_returns {V : Type*} {step : V → A → V}
    {p : V} {w : PosWord A} (h : read step p w.val.toList = p) (k : ℕ) :
    read step p (w.powSucc k).val.toList = p := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simpa only [PosWord.powSucc, PosWord.val_mul, FreeMonoid.toList_mul,
      read_append, ih] using h

private theorem noncommuting_of_equal_length {u v : PosWord A}
    (h : u.val.toList.length = v.val.toList.length) (hne : u ≠ v) :
    u.val * v.val ≠ v.val * u.val := by
  intro hc
  have ht := congrArg (fun w : FreeMonoid A => w.toList.take u.val.toList.length) hc
  simp only [FreeMonoid.toList_mul,
    List.take_append_of_le_length (Nat.le_refl u.val.toList.length),
    List.take_append_of_le_length h.le] at ht
  rw [h, List.take_length] at ht
  exact hne (Subtype.ext (FreeMonoid.toList.injective (by
    simpa only [← h, List.take_length] using ht)))

namespace ReadingAction

variable (T : ReadingAction S Q)

theorem pair_returns_implies_not_fibreCondition [Fintype S]
    (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (h : ∃ p, Mergeable (T.step s) p ∧ DistinctEqualLengthReturns (pairStep (T.step s)) p) :
    ¬ FibreCondition K s := by
  classical
  obtain ⟨p, ⟨hp, q, z, hz⟩, u, v, hne, hlen, hu, hv⟩ := h
  have hu0 : u ≠ [] := by
    intro e
    have hv0 : v = [] := List.length_eq_zero_iff.mp (hlen.symm.trans (by simp [e]))
    exact hne (e.trans hv0.symm)
  have huPos : 0 < u.length := Nat.pos_of_ne_zero (fun h => hu0 (List.length_eq_zero_iff.mp h))
  let n := Fintype.card S + 1
  let encode (ds : Fin n → Bool) : PosWord A := ⟨FreeMonoid.ofList (binaryCode u v (List.ofFn ds)), by
    intro e
    have hh := congrArg (fun w : FreeMonoid A => w.toList.length) e
    change (binaryCode u v (List.ofFn ds)).length = ([] : List A).length at hh
    rw [binaryCode_length hlen, List.length_ofFn, List.length_nil] at hh
    exact (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos _) huPos)) hh⟩
  have hex (ds : Fin n → Bool) : (encode ds).val.toList.length = n * u.length := by
    simpa only [encode, FreeMonoid.toList_ofList, List.length_ofFn] using
      binaryCode_length hlen (List.ofFn ds)
  have homit : ¬ Function.Injective (fun ds : Fin n → Bool => s (encode ds)) := by
    intro hi
    have hc := Fintype.card_le_of_injective _ hi
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hc
    exact (Nat.not_le_of_gt ((Nat.lt_succ_self (Fintype.card S)).trans
      (show n < 2^n from Nat.lt_two_pow_self))) hc
  unfold Function.Injective at homit
  push_neg at homit
  obtain ⟨a, b, htype, hdiff⟩ := homit
  have hwords : encode a ≠ encode b := by
    intro eq
    apply hdiff
    apply List.ofFn_injective
    apply binaryCode_injective hlen hne hu0
    exact congrArg (fun w : PosWord A => w.val.toList) eq
  letI : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
  obtain ⟨d, hd, hie⟩ := exists_pos_idempotent_pow (s (encode a) : WithOne S)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let x := (encode a).powSucc k
  let y := (encode b).powSucc k
  have hx : (s x : WithOne S) = (s (encode a) : WithOne S) ^ (k + 1) :=
    withOne_map_powSucc s (encode a) k
  have hy : (s y : WithOne S) = (s (encode b) : WithOne S) ^ (k + 1) :=
    withOne_map_powSucc s (encode b) k
  have ht : s y = s x := by
    apply Option.some.inj
    change (s y : WithOne S) = (s x : WithOne S)
    rw [hy, hx, htype]
  have hid : s x * s x = s x := by
    apply Option.some.inj
    change (↑(s x * s x) : WithOne S) = (s x : WithOne S)
    rw [WithOne.coe_mul, hx]
    exact hie
  have hl : (encode a).val.toList.length = (encode b).val.toList.length :=
    (hex a).trans (hex b).symm
  have hxy : x ≠ y := by
    intro eq
    apply hwords
    have hx' := recover_first_power (encode a) k
    have hy' := recover_first_power (encode b) k
    apply Subtype.ext
    apply FreeMonoid.toList.injective
    rw [← hx', ← hy', hl]
    exact congrArg (fun w : PosWord A => w.val.toList.take (encode b).val.toList.length) eq
  have powLen (w : PosWord A) (k : ℕ) :
      (w.powSucc k).val.toList.length = (k+1) * w.val.toList.length := by
    induction k with
    | zero => simp [PosWord.powSucc]
    | succ k ih =>
      simp only [PosWord.powSucc, PosWord.val_mul, FreeMonoid.toList_mul,
        List.length_append, ih, Nat.succ_eq_add_one, Nat.add_mul, one_mul]
  have hlxy : x.val.toList.length = y.val.toList.length := by
    simp only [x, y, powLen, hl]
  have hfix : read (pairStep (T.step s)) p x.val.toList = p :=
    power_returns (binaryCode_returns hu hv (List.ofFn a)) k
  rw [read_pairStep, T.read_positive, T.read_positive] at hfix
  have hz0 : z ≠ [] := by
    intro hz'
    subst z
    exact hp ((congrArg Prod.fst hz).trans (congrArg Prod.snd hz).symm)
  let z' : PosWord A := ⟨FreeMonoid.ofList z, fun h => hz0 (congrArg FreeMonoid.toList h)⟩
  change read (pairStep (T.step s)) p z'.val.toList = (q, q) at hz
  rw [read_pairStep, T.read_positive, T.read_positive] at hz
  have he := (T.transient_iff_fixed_merge K hid).mpr
    ⟨p.1, p.2, hp, congrArg Prod.fst hfix, congrArg Prod.snd hfix,
      s z', (congrArg Prod.fst hz).trans (congrArg Prod.snd hz).symm⟩
  intro hF
  exact noncommuting_of_equal_length hlxy hxy (hF (s x) hid he x y rfl ht)

/-- The complete decision predicate of Proposition 6.3, including
the equivalence with a labelled SCC branch via path semantics.
No implementation or complexity upper/lower bound is claimed here. -/
theorem fibreCondition_failure_iff_pair_branch [Fintype S] (K : MinimalIdeal S)
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s) :
    (¬ FibreCondition K s) ↔
    (∃ p, Mergeable (T.step s) p ∧ InternalBranch (pairStep (T.step s)) p) := by
  rw [← pair_returns_iff_internalBranch]
  exact ⟨T.not_fibreCondition_implies_pair_returns K s onto,
    T.pair_returns_implies_not_fibreCondition K s⟩

end ReadingAction
end P11.FixedTyping
