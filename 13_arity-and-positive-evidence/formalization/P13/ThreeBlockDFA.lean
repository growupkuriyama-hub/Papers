import Lean

/-! Paper 13, “Three blocks”: the DFA witness yields the block-language
witness. This file uses only Lean core, with no finite-semigroup or
complexity assumptions for this direction. -/
namespace P13.ThreeBlockDFA

variable {A Q : Type}

def run (step : Q → A → Q) (p : Q) : List A → Q
  | [] => p
  | a :: w => run step (step p a) w

theorem run_append (step : Q → A → Q) (p : Q) (u v : List A) :
    run step p (u ++ v) = run step (run step p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih => exact ih (step p a)

def repeatWord (w : List A) : Nat → List A
  | 0 => []
  | n + 1 => w ++ repeatWord w n

theorem repeatWord_length (w : List A) (n : Nat) :
    (repeatWord w n).length = n * w.length := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih => simp [repeatWord, ih, Nat.succ_mul, Nat.add_comm]

theorem repeatWord_take (w : List A) (n : Nat) :
    (repeatWord w (n + 1)).take w.length = w := by
  simp [repeatWord]

theorem run_repeat_fixed (step : Q → A → Q) {p : Q} {w : List A}
    (hp : run step p w = p) (n : Nat) : run step p (repeatWord w n) = p := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [repeatWord, run_append, hp] using ih

theorem run_repeat_reset (step : Q → A → Q) {p q : Q} {w : List A}
    (hp : run step p w = q) (hq : run step q w = q) (n : Nat) :
    run step p (repeatWord w (n + 1)) = q := by
  simpa [repeatWord, run_append, hp] using run_repeat_fixed step hq n

inductive Block where
  | left
  | right
  | reset
  deriving DecidableEq

def spell (u v z : List A) : Block → List A
  | .left => u
  | .right => v
  | .reset => z

def encode (u v z : List A) : List Block → List A
  | [] => []
  | b :: bs => spell u v z b ++ encode u v z bs

theorem run_encode (step : Q → A → Q) {p q : Q} {u v z : List A}
    (hu : run step p u = p) (hu' : run step q u = q)
    (hv : run step p v = p) (hv' : run step q v = q)
    (hz : run step p z = q) (hz' : run step q z = q) (bs : List Block) :
    (run step p (encode u v z bs) = (if Block.reset ∈ bs then q else p)) ∧
    run step q (encode u v z bs) = q := by
  induction bs with
  | nil => simp [encode, run]
  | cons b bs ih =>
    rcases ih with ⟨ihp, ihq⟩
    cases b <;> simp [encode, spell, run_append, hu, hu', hv, hv', hz, hz',
      ihp, ihq, List.mem_cons]

/-- Positive products of the given blocks, with or without the reset. -/
def product (u v z w : List A) : Prop :=
  ∃ bs : List Block, bs ≠ [] ∧ encode u v z bs = w

def cleanProduct (u v z w : List A) : Prop :=
  ∃ bs : List Block, bs ≠ [] ∧ Block.reset ∉ bs ∧ encode u v z bs = w

/-- The exact block-language conclusion in (b) from the DFA conditions (c).
The witnesses are positive, pairwise distinct, and of the same length. -/
theorem dfa_to_three_blocks
    (step : Q → A → Q) (accept : Q → Bool) (i p q : Q)
    (pre post u v z : List A)
    (hp : run step i pre = p)
    (ha : accept (run step p post) = true)
    (hr : accept (run step q post) = false)
    (hu : run step p u = p) (hu' : run step q u = q)
    (hv : run step p v = p) (hv' : run step q v = q)
    (hz : run step p z = q) (hz' : run step q z = q)
    (huv : u ≠ v) (hlen : u.length = v.length)
    (upos : 0 < u.length) (zpos : 0 < z.length) :
    ∃ U V Z : List A, U = repeatWord u z.length ∧ V = repeatWord v z.length ∧
      Z = repeatWord z u.length ∧ 0 < U.length ∧ U.length = V.length ∧ U.length = Z.length ∧
      U ≠ V ∧ U ≠ Z ∧ V ≠ Z ∧
      ∀ w, product U V Z w →
        (accept (run step i (pre ++ w ++ post)) = true ↔ cleanProduct U V Z w) := by
  let U := repeatWord u z.length
  let V := repeatWord v z.length
  let Z := repeatWord z u.length
  have hU : run step p U = p := run_repeat_fixed step hu _
  have hV : run step p V = p := run_repeat_fixed step hv _
  have hZ : run step p Z = q := by
    cases h : u.length with
    | zero => omega
    | succ n =>
      unfold Z
      rw [h]
      exact run_repeat_reset step hz hz' n
  have hpq : p ≠ q := by
    intro e
    rw [e, hr] at ha
    contradiction
  have hUV : U ≠ V := by
    intro e
    apply huv
    have he := congrArg (List.take u.length) e
    cases h : z.length with
    | zero => omega
    | succ n =>
      unfold U V at he
      rw [h, repeatWord_take, hlen, repeatWord_take] at he
      exact he
  have hUZ : U ≠ Z := by
    intro e
    apply hpq
    rw [e, hZ] at hU
    exact hU.symm
  have hVZ : V ≠ Z := by
    intro e
    apply hpq
    rw [e, hZ] at hV
    exact hV.symm
  refine ⟨U, V, Z, rfl, rfl, rfl, ?_, ?_, ?_, hUV, hUZ, hVZ, ?_⟩
  · simpa [U, repeatWord_length] using Nat.mul_pos zpos upos
  · simp [U, V, repeatWord_length, hlen]
  · simp [U, Z, repeatWord_length, Nat.mul_comm]
  intro w hw
  have encoded (bs : List Block) :
      accept (run step i (pre ++ encode U V Z bs ++ post)) = true ↔
        Block.reset ∉ bs := by
    rw [run_append, run_append, hp,
      (run_encode step hU (run_repeat_fixed step hu' _) hV
        (run_repeat_fixed step hv' _) hZ (run_repeat_fixed step hz' _) bs).1]
    by_cases h : Block.reset ∈ bs <;> simp [h, ha, hr]
  constructor
  · intro h
    obtain ⟨bs, hbs, rfl⟩ := hw
    exact ⟨bs, hbs, (encoded bs).mp h, rfl⟩
  · rintro ⟨bs, _, clean, rfl⟩
    exact (encoded bs).mpr clean

/-- (a) implies (b) without finite enumeration, using a total word-value
map into the monoid obtained by adjoining the manuscript's fresh identity.
The empty word acts as a right identity, which is the only empty-word
law used in realizing this value map as a DFA. -/
theorem exposed_to_three_blocks
    {S : Type} [Mul S] (assoc : ∀ x y z : S, (x * y) * z = x * (y * z))
    (value : List A → S) (hmul : ∀ x y, value (x ++ y) = value x * value y)
    (hempty : ∀ x, x * value [] = x)
    (accept : S → Bool) (e f : S) (pre post x y z : List A)
    (hee : e * e = e) (hef : e * f = f) (hfe : f * e = f) (hff : f * f = f)
    (hx : value x = e) (hy : value y = e) (hz : value z = f)
    (hxy : x ++ y ≠ y ++ x)
    (zpos : 0 < z.length)
    (ha : accept (value pre * e * value post) = true)
    (hr : accept (value pre * f * value post) = false) :
    ∃ U V Z : List A, 0 < U.length ∧ U.length = V.length ∧ U.length = Z.length ∧
      U ≠ V ∧ U ≠ Z ∧ V ≠ Z ∧
      ∀ w, product U V Z w →
        (accept (value (pre ++ w ++ post)) = true ↔ cleanProduct U V Z w) := by
  let step := fun (s : S) (a : A) => s * value [a]
  have eval (s : S) (w : List A) : run step s w = s * value w := by
    induction w generalizing s with
    | nil => exact (hempty s).symm
    | cons a w ih =>
      change run step (s * value [a]) w = s * value ([a] ++ w)
      rw [ih, assoc, hmul]
  have hreach : run step (value []) (pre ++ (x ++ y)) = value pre * e := by
    have left (w : List A) : value [] * value w = value w := (hmul [] w).symm
    rw [eval, left, hmul, hmul, hx, hy, hee]
  have hepre : value pre * e * e = value pre * e := by rw [assoc, hee]
  have hfpre : value pre * f * e = value pre * f := by rw [assoc, hfe]
  have hefpre : value pre * e * f = value pre * f := by rw [assoc, hef]
  have hffpre : value pre * f * f = value pre * f := by rw [assoc, hff]
  have hu {s : S} : run step s (x ++ y) = s * e := by rw [eval, hmul, hx, hy, hee]
  have hv {s : S} : run step s (y ++ x) = s * e := by rw [eval, hmul, hx, hy, hee]
  have hzstep {s : S} : run step s z = s * f := by rw [eval, hz]
  have hlen : (x ++ y).length = (y ++ x).length := by
    simp [Nat.add_comm]
  have upos : 0 < (x ++ y).length := by
    have pos : x ≠ [] := by
      rintro rfl
      exact hxy (by simp)
    cases x with
    | nil => contradiction
    | cons a xs => simp
  obtain ⟨U, V, Z, hUa, hVa, hZa, uPos, uvLength, uzLength, uv, uz, vz, classify⟩ :=
    dfa_to_three_blocks step accept (value []) (value pre * e) (value pre * f)
      (pre ++ (x ++ y)) post (x ++ y) (y ++ x) z hreach
      (by rwa [eval]) (by rwa [eval])
      (hu.trans hepre) (hu.trans hfpre) (hv.trans hepre) (hv.trans hfpre)
      (hzstep.trans hefpre) (hzstep.trans hffpre) hxy hlen upos zpos
  have rep {w : List A} {a : S} (h : value w = a) (ha' : a * a = a) (n : Nat) :
      value (repeatWord w (n + 1)) = a := by
    induction n with
    | zero => simpa [repeatWord, hmul, hempty] using h
    | succ n ih =>
      rw [show repeatWord w (n + 1 + 1) = w ++ repeatWord w (n + 1) from rfl,
        hmul, h, ih, ha']
  have hU : value U = e := by
    rw [hUa]
    cases h : z.length with
    | zero => omega
    | succ n =>
      exact rep (by rw [hmul, hx, hy, hee]) hee n
  have hV : value V = e := by
    rw [hVa]
    cases h : z.length with
    | zero => omega
    | succ n =>
      exact rep (by rw [hmul, hx, hy, hee]) hee n
  have hZ : value Z = f := by
    rw [hZa]
    cases h : (x ++ y).length with
    | zero => omega
    | succ n => exact rep hz hff n
  have leftNeutral : ∀ bs : List Block, bs ≠ [] →
      e * value (encode U V Z bs) = value (encode U V Z bs) := by
    rintro (_ | ⟨b, bs⟩) nonempty
    · exact False.elim (nonempty rfl)
    · change e * value (spell U V Z b ++ encode U V Z bs) =
        value (spell U V Z b ++ encode U V Z bs)
      rw [hmul, ← assoc]
      cases b <;> simp [spell, hU, hV, hZ, hee, hef]
  refine ⟨U, V, Z, uPos, uvLength, uzLength, uv, uz, vz, ?_⟩
  intro w hw
  have neutral : e * value w = value w := by
    obtain ⟨bs, hbs, rfl⟩ := hw
    exact leftNeutral bs hbs
  have equal : run step (value []) ((pre ++ (x ++ y)) ++ w ++ post) =
      value (pre ++ w ++ post) := by
    rw [run_append, run_append, hreach, eval, eval, assoc (value pre) e, neutral,
        hmul, hmul]
  simpa only [equal] using classify w hw

end P13.ThreeBlockDFA
