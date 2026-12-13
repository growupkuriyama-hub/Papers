import P11.GeneralPositiveThickness
import P11.CFGSliceThickness
import P11.CFGProductSize
import Mathlib.Tactic.Ring

/-! The three inputs relevant to the degree estimate scale separately:
positive normalization is quadratic, the finite reader contributes a
linear grammar multiplier, and one product adds one thickness factor. -/
namespace P11.FixedTyping.GeneralCFG

open BinaryCFG AlignedBlocks NullableBinaryCFG LetterTransducer

variable {N A : Type*} [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq A]

noncomputable def normalizationBudget (G : GeneralCFG N A) (T : ℕ) := G.presentationSize + T + 2

/-- For fixed block width and alphabet size, one slice product has
linearly many labels and at most cubic ordinary thickness, measured
against the input literal CFG. This theorem concerns a single
product; it need not assume that its input word is already aligned. -/
theorem single_slice_cubic (G : GeneralCFG N A) {T D : ℕ} (hL : G.lang.Nonempty)
    (hT : G.HasShort T) (hD : 0 < D) {pre tail : List A}
    (hp : pre.length < D) (ht : tail.length < D) :
    letI : Fintype G.binary.Retained := Fintype.ofFinite _
    let b := G.normalizationBudget T
    let Q := 2*D + ∑ i : Fin D, Fintype.card A^i.val
    let C := 4*D + 2 + 32*(5*D)*((4*D+4)*D)^2
    let H := sliceGrammar G.binary.retained.positive D pre tail
    Nat.card (LiveLabel H) ≤ (8*Q^2)*b ∧ H.HasShort (C*b^3) := by
  letI : Fintype G.binary.Retained := Fintype.ofFinite _
  letI : Fintype (State D pre tail) := Fintype.ofFinite _
  dsimp only
  let b := G.normalizationBudget T
  let Q := 2*D + ∑ i : Fin D, Fintype.card A^i.val
  let C := 4*D + 2 + 32*(5*D)*((4*D+4)*D)^2
  let P := G.binary.retained.positive
  let U := 2*G.presentationSize*max 1 T
  let n := Fintype.card G.binary.Retained
  have hb : 1 ≤ b := by dsimp [b,normalizationBudget]; omega
  have hb3 : 1 ≤ b^3 := by simpa using Nat.pow_le_pow_left hb 3
  have hb23 : b^2 ≤ b^3 := Nat.pow_le_pow_right hb (by decide)
  have hS : G.presentationSize ≤ b := by dsimp [b,normalizationBudget]; omega
  have htB : max 1 T ≤ b := max_le hb (by dsimp [b,normalizationBudget]; omega)
  have hn : n ≤ 8*b :=
    (G.normalized_size_and_thickness hL hT).2.1.trans (Nat.mul_le_mul_left _ hS)
  have hU : U ≤ 2*b^2 := calc
    _ ≤ (2*b)*b := Nat.mul_le_mul (Nat.mul_le_mul_left _ hS) htB
    _ = _ := by rw [pow_two,Nat.mul_assoc]
  have hpos : 1 ≤ U := Nat.mul_pos
    (Nat.mul_pos (by decide) (G.size_pos hL)) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hQ : Fintype.card (State D pre tail) ≤ Q := by
    have h := state_card_bound D pre tail
    dsimp [Q]
    omega
  constructor
  · have hLive := Nat.card_le_card_of_injective
      (fun x : LiveLabel (sliceGrammar P D pre tail) => x.val) Subtype.val_injective
    apply hLive.trans
    rw [Nat.card_eq_fintype_card,Product.card_cells]
    calc
      _ ≤ (8*b)*Q^2 := Nat.mul_le_mul hn (Nat.pow_le_pow_left hQ _)
      _ = _ := by dsimp [b,Q]; ring
  · have hshortP : BinaryCFG.HasShort P U := G.retained_positive_hasShort hL hT
    let sh : ShortChoice P U := chooseShort hshortP
    have hh : BinaryCFG.HasShort (sliceGrammar P D pre tail) (sliceBound D D n U) := by
      exact slice_hasShort P hD (le_refl D) hp ht hpos sh
    intro X p
    obtain ⟨q,hq⟩ := hh p
    refine ⟨q,hq.trans ?_⟩
    have hterm : (2*(5*D)*n*((4*D+4)*D)^2)*U ≤
        (32*(5*D)*((4*D+4)*D)^2)*b^3 := calc
      _ ≤ (2*(5*D)*(8*b)*((4*D+4)*D)^2)*(2*b^2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn)) hU
      _ = _ := by rw [show (b^3) = b*(b^2) by ring]; ring
    change sliceBound D D n U ≤ C*b^3
    unfold sliceBound
    rw [Nat.add_mul, Nat.one_mul]
    have hU' : U ≤ 2*b^3 := hU.trans (Nat.mul_le_mul_left _ hb23)
    have hsmall : 4*D ≤ (4*D)*b^3 := by simpa using Nat.mul_le_mul_left (4*D) hb3
    rw [show C*b^3 = (4*D)*b^3 + 2*b^3 + (32*(5*D)*((4*D+4)*D)^2)*b^3 by
      dsimp [C]; ring]
    exact max_le (by omega) (by omega)

end P11.FixedTyping.GeneralCFG
