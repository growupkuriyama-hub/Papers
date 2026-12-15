import P13.ThreeBlockDFA
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Opposites
import P11.LocalCorner
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi

namespace P13.ThreeBlockDFA
variable {A M : Type}

theorem encode_append (u v z : List A) (xs ys : List Block) :
    encode u v z (xs ++ ys) = encode u v z xs ++ encode u v z ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encode, ih, List.append_assoc]

theorem encode_length {u v z : List A} (hv : u.length = v.length)
    (hz : u.length = z.length) (xs : List Block) :
    (encode u v z xs).length = xs.length * u.length := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    cases x <;> simp [encode, spell, ← hv, ← hz, ih, Nat.succ_mul, Nat.add_comm]

theorem spell_injective {u v z : List A} (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z) :
    Function.Injective (spell u v z) := by
  intro a b h
  cases a <;> cases b <;> simp_all [spell, eq_comm]

theorem encode_injective {u v z : List A} (hp : 0 < u.length)
    (hv : u.length = v.length) (hz : u.length = z.length)
    (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z) :
    Function.Injective (encode u v z) := by
  have sl (b : Block) : (spell u v z b).length = u.length := by
    cases b <;> simp [spell, ← hv, ← hz]
  intro xs
  induction xs with
  | nil =>
    intro ys h
    have l := congrArg List.length h
    rw [encode_length hv hz, encode_length hv hz] at l
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hpos := Nat.mul_pos (show 0 < (y :: ys).length by simp) hp
      simp only [List.length_nil, Nat.zero_mul] at l
      omega
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil =>
      have l := congrArg List.length h
      rw [encode_length hv hz, encode_length hv hz] at l
      have hpos := Nat.mul_pos (show 0 < (x :: xs).length by simp) hp
      simp only [List.length_nil, Nat.zero_mul] at l
      omega
    | cons y ys =>
      change spell u v z x ++ encode u v z xs =
        spell u v z y ++ encode u v z ys at h
      have takes := congrArg (List.take u.length) h
      have get (b : Block) (w : List A) :
          (spell u v z b ++ w).take u.length = spell u v z b := by
        rw [← sl b, List.take_append_of_le_length (Nat.le_refl _)]
        simp
      rw [get, get] at takes
      have hb := spell_injective uv uz vz takes
      subst y
      exact congrArg (List.cons x) (ih (List.append_cancel_left h))

theorem clean_encode_iff {u v z : List A} (hp : 0 < u.length)
    (hv : u.length = v.length) (hz : u.length = z.length)
    (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z) (xs : List Block) (hx : xs ≠ []) :
    cleanProduct u v z (encode u v z xs) ↔ Block.reset ∉ xs := by
  constructor
  · rintro ⟨ys, _, hr, h⟩
    exact (encode_injective hp hv hz uv uz vz h) ▸ hr
  · exact fun h => ⟨xs, hx, h, rfl⟩

private def boolBlock (b : Bool) : Block := if b then .right else .left

private theorem boolBlock_injective : Function.Injective boolBlock := by
  intro x y h
  cases x <;> cases y <;> simp_all [boolBlock]

private theorem no_reset_boolBlocks (xs : List Bool) :
    Block.reset ∉ xs.map boolBlock := by
  simp only [List.mem_map]
  rintro ⟨b, _, h⟩
  cases b <;> simp [boolBlock] at h

theorem two_clean_products_collide [Fintype M] (value : List A → M)
    {u v z : List A} :
    ∃ a b : List Block, a ≠ [] ∧ b ≠ [] ∧ Block.reset ∉ a ∧ Block.reset ∉ b ∧
      a.length = b.length ∧ a ≠ b ∧ value (encode u v z a) = value (encode u v z b) := by
  classical
  let n := Fintype.card M + 1
  let code := fun (x : Fin n → Bool) => (List.ofFn x).map boolBlock
  have h : ¬ Function.Injective (fun x => value (encode u v z (code x))) := by
    intro hi
    have hc := Fintype.card_le_of_injective _ hi
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hc
    exact (Nat.not_le_of_gt ((Nat.lt_succ_self (Fintype.card M)).trans
      (show n < 2^n from Nat.lt_two_pow_self))) hc
  simp only [Function.Injective, not_forall, Classical.not_imp] at h
  obtain ⟨x, y, he, hne⟩ := h
  have clen (d : Fin n → Bool) : (code d).length = n := by simp [code, n]
  have cnil (d : Fin n → Bool) : code d ≠ [] := by
    intro hh
    have hl := (clen d).symm.trans (congrArg List.length hh)
    simp [n] at hl
  refine ⟨code x, code y, cnil _, cnil _, no_reset_boolBlocks _,
    no_reset_boolBlocks _, (clen _).trans (clen _).symm, ?_, he⟩
  intro hh
  apply hne
  exact List.ofFn_injective ((List.map_injective_iff.mpr boolBlock_injective) hh)


private theorem encode_repeat (u v z : List A) (a : List Block) (n : Nat) :
    encode u v z (repeatWord a n) = repeatWord (encode u v z a) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeatWord, encode_append, ih]

private theorem noncommuting {u v : List A} (hl : u.length = v.length) (hn : u ≠ v) :
    u ++ v ≠ v ++ u := by
  intro h
  apply hn
  have he := congrArg (List.take u.length) h
  have hu : (u ++ v).take u.length = u := by simp
  have hv : (v ++ u).take u.length = v := by rw [hl]; simp
  rwa [hu, hv] at he

variable [Monoid M]

private theorem value_repeat (value : List A → M) (one : value [] = 1)
    (mul : ∀ x y, value (x ++ y) = value x * value y) (w : List A) (n : Nat) :
    value (repeatWord w n) = value w ^ n := by
  induction n with
  | zero => simpa [repeatWord] using one
  | succ n ih => simp [repeatWord, mul, ih, pow_succ']

private theorem positive_block_repeat {a : List Block} (ha : a ≠ []) (n : Nat) :
    repeatWord a (n + 1) ≠ [] := by
  intro e
  exact ha (List.append_eq_nil_iff.mp e).1

private theorem reset_free_repeat {a : List Block} (ha : Block.reset ∉ a) (n : Nat) :
    Block.reset ∉ repeatWord a n := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih => simp [repeatWord, ha, ih]

/-- (b) implies (a): a finite collision gives the noncommuting positive
fibre and a lower, strictly distinct idempotent in the same recognizing
monoid. All three type values in the conclusion are witnessed by words;
in the fresh-identity extension they therefore come from the positive
semigroup, not from the adjoined identity. -/
theorem three_blocks_to_exposed [Fintype M] (value : List A → M)
    (one : value [] = 1) (mul : ∀ x y, value (x ++ y) = value x * value y)
    (accept : M → Bool) (pre post u v z : List A)
    (hp : 0 < u.length) (hv : u.length = v.length) (hz : u.length = z.length)
    (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z)
    (spec : ∀ w, product u v z w →
      (accept (value (pre ++ w ++ post)) = true ↔ cleanProduct u v z w)) :
    ∃ X Y Z : List A, X ≠ [] ∧ Y ≠ [] ∧ Z ≠ [] ∧
      X.length = Y.length ∧ X ++ Y ≠ Y ++ X ∧
      value Y = value X ∧ value X * value X = value X ∧
      value Z * value Z = value Z ∧ value X * value Z = value Z ∧
      value Z * value X = value Z ∧ value Z ≠ value X ∧
      accept (value pre * value X * value post) = true ∧
      accept (value pre * value Z * value post) = false := by
  classical
  obtain ⟨a, b, ha, hb, ar, br, hl, hn, hType⟩ :=
    two_clean_products_collide value (u := u) (v := v) (z := z)
  let ra := encode u v z a
  let rb := encode u v z b
  have hrlen : ra.length = rb.length := by
    simp [ra, rb, encode_length hv hz, hl]
  have hrne : ra ≠ rb := fun h => hn (encode_injective hp hv hz uv uz vz h)
  obtain ⟨N, hN, hid⟩ := P11.FixedTyping.exists_pos_idempotent_pow (value ra)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let Aseq := repeatWord a (n + 1)
  let Bseq := repeatWord b (n + 1)
  let X := encode u v z Aseq
  let Y := encode u v z Bseq
  have hX : X = repeatWord ra (n + 1) := encode_repeat u v z a _
  have hY : Y = repeatWord rb (n + 1) := encode_repeat u v z b _
  have xylen : X.length = Y.length := by rw [hX, hY, repeatWord_length, repeatWord_length, hrlen]
  have xyne : X ≠ Y := by
    intro he
    apply hrne
    have hh := congrArg (List.take ra.length) he
    rw [hX, hY, repeatWord_take, hrlen, repeatWord_take] at hh
    exact hh
  have Xne : X ≠ [] := by
    intro h
    exact positive_block_repeat ha n (encode_injective hp hv hz uv uz vz h)
  have Yne : Y ≠ [] := by
    intro h
    exact positive_block_repeat hb n (encode_injective hp hv hz uv uz vz h)
  have hTy : value Y = value X := by
    rw [hX, hY, value_repeat value one mul, value_repeat value one mul]
    exact congrArg (fun x : M => x ^ (n + 1)) hType.symm
  have hei : value X * value X = value X := by
    rw [hX, value_repeat value one mul]
    exact hid
  let middle := Aseq ++ .reset :: Aseq
  let c := value (encode u v z middle)
  have hce : c = value X * value z * value X := by
    simp [middle, c, encode_append, encode, spell, mul, X, mul_assoc]
  have ec : value X * c = c := by rw [hce, ← mul_assoc, ← mul_assoc, hei]
  have ce : c * value X = c := by rw [hce, mul_assoc (value X * value z), hei]
  obtain ⟨D, hD, hdi⟩ := P11.FixedTyping.exists_pos_idempotent_pow c
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  let Zseq := repeatWord middle (d + 1)
  let Z := encode u v z Zseq
  have midReset : Block.reset ∈ middle := by simp [middle]
  have zReset : Block.reset ∈ Zseq := by simp [Zseq, repeatWord, midReset]
  have zNonempty : Zseq ≠ [] := fun h => by simp [h] at zReset
  have Zne : Z ≠ [] := by
    intro h
    exact zNonempty (encode_injective hp hv hz uv uz vz h)
  have Zval : value Z = c ^ (d + 1) := by
    rw [show Z = repeatWord (encode u v z middle) (d+1) from encode_repeat u v z middle _,
      value_repeat value one mul]
  have xa : accept (value pre * value X * value post) = true := by
    rw [← mul, ← mul]
    exact (spec X ⟨Aseq, positive_block_repeat ha n, rfl⟩).mpr
      ⟨Aseq, positive_block_repeat ha n, reset_free_repeat ar _, rfl⟩
  have zr : accept (value pre * value Z * value post) = false := by
    rw [← mul, ← mul]
    cases h : accept (value (pre ++ Z ++ post)) with
    | false => rfl
    | true =>
      have hclean := (spec Z ⟨Zseq, zNonempty, rfl⟩).mp h
      exact False.elim ((clean_encode_iff hp hv hz uv uz vz _ zNonempty).mp hclean zReset)
  have ediff : value Z ≠ value X := by
    intro eq
    rw [eq, xa] at zr
    contradiction
  exact ⟨X, Y, Z, Xne, Yne, Zne, xylen, noncommuting xylen xyne, hTy, hei,
    (by rwa [Zval]), (by rw [Zval, pow_succ', ← mul_assoc, ec]),
    (by rw [Zval, pow_succ, mul_assoc, ce]), ediff, xa, zr⟩

variable {Q : Type}

/-- Transition words are multiplied in reading order. -/
def transitionValue (step : Q → A → Q) (w : List A) : (Function.End Q)ᵐᵒᵖ :=
  MulOpposite.op (fun p => run step p w)

theorem transitionValue_append (step : Q → A → Q) (a b : List A) :
    transitionValue step (a ++ b) = transitionValue step a * transitionValue step b := by
  apply MulOpposite.unop_injective
  funext p
  exact run_append step p a b

/-- (b) implies (c) for each complete finite recognizer, not just a selected
transition presentation. Accepting and rejecting pads are the original
pads of the three-block witness. -/
theorem three_blocks_to_dfa [Fintype Q] (step : Q → A → Q)
    (accept : Q → Bool) (i : Q) (pre post u v z : List A)
    (hp : 0 < u.length) (hv : u.length = v.length) (hz : u.length = z.length)
    (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z)
    (spec : ∀ w, product u v z w →
      (accept (run step i (pre ++ w ++ post)) = true ↔ cleanProduct u v z w)) :
    ∃ p q : Q, (∃ pad, run step i pad = p) ∧
      (∃ suffix, accept (run step p suffix) = true ∧ accept (run step q suffix) = false) ∧
      (∃ reset, reset ≠ [] ∧ run step p reset = q ∧ run step q reset = q) ∧
      ∃ X Y : List A, X ≠ [] ∧ Y ≠ [] ∧ X.length = Y.length ∧ X ≠ Y ∧
        run step p X = p ∧ run step q X = q ∧ run step p Y = p ∧ run step q Y = q := by
  classical
  letI : Fintype (Function.End Q)ᵐᵒᵖ :=
    Fintype.ofEquiv (Q → Q)
      (show (Q → Q) ≃ (Function.End Q)ᵐᵒᵖ from MulOpposite.opEquiv)
  let value := transitionValue step
  let output := fun w : (Function.End Q)ᵐᵒᵖ => accept (MulOpposite.unop w i)
  obtain ⟨X, Y, Z, xne, yne, zne, hlen, hnc, hTy, hXX, hZZ, hXZ, hZX, _, ha, hr⟩ :=
    three_blocks_to_exposed value rfl (transitionValue_append step) output pre post u v z
      hp hv hz uv uz vz spec
  let p := run step (run step i pre) X
  let q := run step (run step i pre) Z
  have hY (s : Q) : run step s Y = run step s X :=
    congrArg (fun t : (Function.End Q)ᵐᵒᵖ => MulOpposite.unop t s) hTy
  have h1 : run step p X = p :=
    congrArg (fun t : (Function.End Q)ᵐᵒᵖ => MulOpposite.unop t (run step i pre)) hXX
  have h2 : run step q X = q :=
    congrArg (fun t : (Function.End Q)ᵐᵒᵖ => MulOpposite.unop t (run step i pre)) hZX
  have h3 : run step p Z = q :=
    congrArg (fun t : (Function.End Q)ᵐᵒᵖ => MulOpposite.unop t (run step i pre)) hXZ
  have h4 : run step q Z = q :=
    congrArg (fun t : (Function.End Q)ᵐᵒᵖ => MulOpposite.unop t (run step i pre)) hZZ
  exact ⟨p, q, ⟨pre ++ X, run_append step i pre X⟩, ⟨post, ha, hr⟩,
    ⟨Z, zne, h3, h4⟩, X, Y, xne, yne, hlen, (fun h => hnc (by rw [h])),
    h1, h2, (hY p).trans h1, (hY q).trans h2⟩

end P13.ThreeBlockDFA
