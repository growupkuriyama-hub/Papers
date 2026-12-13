import P13.DiagonalNormalizedEvidence
import P13.OriginalRuleThickness

/-! Original CFG parameters for Appendix C. An explicit rule-use
thickness gives degree eight; bounding positive thickness using
ordinary (possibly zero) least yields gives degree eleven instead. -/
namespace P13.OneHole
open P11 P11.FixedTyping P11.FixedTyping.DirectWordRec P11.FixedTyping.NullableBinaryCFG
open P13.OriginalThickness FreeMonoid

variable {A S : Type*} [Semigroup S] [Fintype S] [Fintype A] [DecidableEq A] [DecidableEq S]

local instance : DecidableEq (Word A) := wordListDecEq
local instance : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
local instance : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))

def BoundedWordEvidence (s : Word A →* WithOne S) (L : Set (Word A)) (B : ℕ) : Prop :=
  ∃ F σ, Characteristic s L F ∧
    TxtExOn (executableMachine s).hyp (executableMachine s).lang L ∧
    SemanticLock (executableMachine s).hyp (executableMachine s).lang L σ ∧
    (∑ w ∈ F, (w.length+1))≤B ∧ (σ.map fun w => w.length+1).sum≤B

omit [Fintype S] in
theorem BoundedWordEvidence.mono {s : Word A →* WithOne S} {L : Set (Word A)} {B C : ℕ}
    (h : BoundedWordEvidence s L B) (hBC : B≤C) : BoundedWordEvidence s L C := by
  obtain ⟨F,σ,hC,hLearn,hLock,hF,hS⟩ := h
  exact ⟨F,σ,hC,hLearn,hLock,hF.trans hBC,hS.trans hBC⟩

theorem diagonal_degree_from_positive_thickness (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (hF : FibreCondition K s) :
    ∃ c : ℕ, ∀ {N : Type*} [Fintype N] [DecidableEq N] (G : GeneralCFG N A)
      (_ : G.lang.Nonempty) (_ : PositiveWordSubst G.lang s) {T : ℕ} (_ : 0<T),
      BinaryCFG.HasShort G.binary.retained.positive T →
      BoundedWordEvidence (extendTyping s) G.lang (c*G.presentationSize^5*T^3) := by
  obtain ⟨c,h⟩ := diagonal_evidence_rule_table K s onto hF
  refine ⟨c*8^5,?_⟩
  intro N _ _ G hL hS T hT hShort
  have hL' : G.binary.lang.Nonempty := G.binary_lang.symm ▸ hL
  have hS' : PositiveWordSubst G.binary.lang s := G.binary_lang.symm ▸ hS
  have hw : BoundedWordEvidence (extendTyping s) G.binary.lang (c*G.binaryTable.presentationSize^5*T^3) :=
    h G.binaryTable hL' hS' hT hShort
  rw [G.binary_lang] at hw
  exact hw.mono ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left G.binary_size_bound _))).trans_eq
    (by rw [mul_pow]; ring))

/-- Degree eight in size plus actual rule-use thickness. Neither
normalization nor the learning witnesses add a further size factor. -/
theorem diagonal_degree_eight (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (hF : FibreCondition K s) :
    ∃ c : ℕ, ∀ {N : Type*} [Fintype N] [DecidableEq N] (G : GeneralCFG N A)
      (_ : G.lang.Nonempty) (_ : PositiveWordSubst G.lang s) {T : ℕ},
      RuleThickness G T →
      BoundedWordEvidence (extendTyping s) G.lang (c*G.presentationSize^5*T^3) := by
  obtain ⟨c,h⟩ := diagonal_degree_from_positive_thickness K s onto hF
  refine ⟨c,?_⟩
  intro N _ _ G hL hS T hT
  exact h G hL hS hT.1 (retained_positive_rule_thickness hT)

theorem diagonal_degree_eight_sum (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (hF : FibreCondition K s) :
    ∃ c : ℕ, ∀ {N : Type*} [Fintype N] [DecidableEq N] (G : GeneralCFG N A)
      (_ : G.lang.Nonempty) (_ : PositiveWordSubst G.lang s) {T : ℕ},
      RuleThickness G T →
      BoundedWordEvidence (extendTyping s) G.lang (c*(G.presentationSize+T)^8) := by
  obtain ⟨c,h⟩ := diagonal_degree_eight K s onto hF
  refine ⟨c,?_⟩
  intro N _ _ G hL hS T hT
  refine (h G hL hS hT).mono ?_
  rw [Nat.mul_assoc,pow_add _ 5 3]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.le_add_right _ _) _) (Nat.pow_le_pow_left (Nat.le_add_left _ _) _))

/-- Degree eleven in size plus the ordinary shortest productive
yield bound allowing zero, with no rule-use certificate needed. -/
theorem diagonal_degree_eleven (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (hF : FibreCondition K s) :
    ∃ c : ℕ, ∀ {N : Type*} [Fintype N] [DecidableEq N] (G : GeneralCFG N A)
      (_ : G.lang.Nonempty) (_ : PositiveWordSubst G.lang s) {T : ℕ},
      G.HasShort T →
      BoundedWordEvidence (extendTyping s) G.lang (c*(G.presentationSize+T+2)^11) := by
  obtain ⟨c,h⟩ := diagonal_degree_from_positive_thickness K s onto hF
  refine ⟨8*c,?_⟩
  intro N _ _ G hL hS T hT
  let g := G.presentationSize
  let B := g+T+2
  have hPos : 0<2*g*max 1 T := Nat.mul_pos (Nat.mul_pos (by decide) (G.size_pos hL))
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))
  refine (h G hL hS hPos (G.retained_positive_hasShort hL hT)).mono ?_
  have hEq : c*g^5*(2*g*max 1 T)^3=8*c*g^8*(max 1 T)^3 := by ring
  change c*g^5*(2*g*max 1 T)^3≤8*c*B^11
  rw [hEq,Nat.mul_assoc,pow_add _ 8 3]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (show g≤B by dsimp [B]; omega) _)
    (Nat.pow_le_pow_left (max_le (by dsimp [B]; omega) (by dsimp [B]; omega)) _))

end P13.OneHole
