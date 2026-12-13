import P13.LoopMove

/-! Transfer of one loop between an arbitrary positive power and a fresh block.
This is the rewrite used by the current proof of Paper 13, Theorem 3.5. -/
namespace P13.LoopCut

open P11.FixedTyping

variable {A S : Type*} [Semigroup S]

private theorem mul_ne_one_right (x : Word A) (a : PosWord A) : x*a.val ≠ 1 := by
  intro h
  have hlen := congrArg FreeMonoid.length h
  rw [FreeMonoid.length_mul, FreeMonoid.length_one] at hlen
  exact a.property (FreeMonoid.length_eq_zero.mp (by omega))

/-- Every positive exponent of the block licenses the same switch. -/
theorem move_from_power (D : LoopCut A) (s : PosWord A →ₙ* S)
    {L : Set (Word A)} (hs : D.Agrees s) (hL : SubTwo L s) (j : ℕ)
    {l r : Word A} (h : l * D.z (j+1) * r ∈ L) :
    TwoDist L D.pre D.rightLong D.leftLong D.post := by
  let g : PosWord A := ⟨D.u^j * D.anchor.val, mul_ne_one_right _ _⟩
  let c : TwoContext A := ⟨l, g, r⟩
  apply hL hs.1 hs.2
  refine ⟨c, ?_, ?_⟩
  · simpa only [c, g, TwoContext.fill, rightLong, z, pow_succ, u, v, mul_assoc] using h
  · simpa only [c, g, TwoContext.fill, leftLong, z, pow_succ', mul_assoc] using h

private def transferGap (D : LoopCut A) (i : ℕ) (X : Word A) : PosWord A :=
  ⟨D.u^(i+1) * D.anchor.val * D.post.val * X * D.pre.val * D.anchor.val,
    mul_ne_one_right _ _⟩

private theorem fill_transfer_left (D : LoopCut A) (i : ℕ) (X l r : Word A) :
    (TwoContext.mk l (D.transferGap i X) r).fill D.pre D.rightLong =
      l * (D.z (i+1) * X * D.z 1) * r := by
  simp only [TwoContext.fill, transferGap, rightLong, z, pow_one, u, v, mul_assoc]

private theorem fill_transfer_right (D : LoopCut A) (i : ℕ) (X l r : Word A) :
    (TwoContext.mk l (D.transferGap i X) r).fill D.leftLong D.post =
      l * (D.z (i+2) * X * D.z 0) * r := by
  simp only [TwoContext.fill, transferGap, leftLong, z, pow_succ' D.u (i+1),
    pow_zero, mul_one, mul_assoc]

/-- Either side can license the transfer, using its own leading block.
No spare third occurrence is needed. -/
theorem transfer_power (D : LoopCut A) (s : PosWord A →ₙ* S)
    (hs : D.Agrees s) (i : ℕ) (X : Word A) {L : Set (Word A)} (hL : SubTwo L s) :
    WordDist L (D.z (i+1) * X * D.z 1) (D.z (i+2) * X * D.z 0) := by
  intro l r
  let c : TwoContext A := ⟨l, D.transferGap i X, r⟩
  have hleft := D.fill_transfer_left i X l r
  have hright := D.fill_transfer_right i X l r
  constructor
  · intro h
    have hocc : l * D.z (i+1) * (X * D.z 1 * r) ∈ L := by
      simpa only [mul_assoc] using h
    have hdist := D.move_from_power s hs hL i hocc c
    rw [hleft, hright] at hdist
    exact hdist.mp h
  · intro h
    have hocc : l * D.z (i+2) * (X * D.z 0 * r) ∈ L := by
      simpa only [mul_assoc] using h
    have hdist := D.move_from_power s hs hL (i+1) hocc c
    rw [hleft, hright] at hdist
    exact hdist.mpr h

theorem transfer_power_type (D : LoopCut A) (s : PosWord A →ₙ* S)
    (hs : D.Agrees s) (i : ℕ) (X : Word A) :
    extendTyping s (D.z (i+1) * X * D.z 1) =
      extendTyping s (D.z (i+2) * X * D.z 0) := by
  have h := D.type_move s hs (D.transferGap i X).val
  have hl := D.fill_transfer_left i X 1 1
  have hr := D.fill_transfer_right i X 1 1
  simp only [TwoContext.fill, one_mul, mul_one] at hl hr
  rw [← hl, ← hr]
  simpa only [mul_assoc] using h

theorem transfer_power_length (D : LoopCut A) (i : ℕ) (X : Word A) :
    (D.z (i+1) * X * D.z 1).length = (D.z (i+2) * X * D.z 0).length := by
  simp only [z, pow_succ' D.u (i+1), pow_one, pow_zero, mul_one, FreeMonoid.length_mul]
  omega

theorem transfer_power_counts (D : LoopCut A) [BEq A] (i : ℕ) (X : Word A) (a : A) :
    (D.z (i+1) * X * D.z 1).toList.count a = (D.z (i+2) * X * D.z 0).toList.count a := by
  simp only [z, pow_succ' D.u (i+1), pow_one, pow_zero, mul_one,
    FreeMonoid.toList_mul, List.count_append]
  omega

end P13.LoopCut

namespace P13

open P11.FixedTyping

/-- Lemma 4.3: an occurrence of four copies is a certificate for moving
one copy across every positive gap, even in other sentences. -/
theorem move_idempotent_powers {A S : Type*} [Semigroup S]
    {L : Set (Word A)} {s : PosWord A →ₙ* S} (hL : SubTwo L s)
    (a : PosWord A) (ha : s a * s a = s a)
    (hocc : ∃ l r : Word A, l * a.val^4 * r ∈ L) (Y : PosWord A) :
    WordDist L (a.val * Y.val * a.val^2) (a.val^2 * Y.val * a.val) := by
  have ht : s (a*a) = s a := (map_mul s a a).trans ha
  obtain ⟨l, r, hov⟩ := hocc
  have hv : (a*a).val = a.val*a.val := rfl
  have hfour : a.val^4 = a.val * a.val * a.val * a.val := by
    rw [show (4 : ℕ) = 3+1 by rfl, pow_succ, show (3 : ℕ) = 2+1 by rfl,
      pow_succ, pow_two]
  have hshare : ∃ c : TwoContext A, c.fill a (a*a) ∈ L ∧ c.fill (a*a) a ∈ L := by
    refine ⟨⟨l,a,r⟩,?_,?_⟩ <;>
      simpa only [TwoContext.fill, hv, hfour, mul_assoc] using hov
  intro p q
  simpa only [TwoContext.fill, hv, pow_two, mul_assoc] using hL ht.symm ht hshare ⟨p,Y,q⟩

end P13
