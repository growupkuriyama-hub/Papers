import P13.DiagonalNormalizedReps
import P11.PolynomialWordEvidence

/-! Sharp degree eight for the original word learner on binary
rule tables, including both empty productions and the empty datum.
The bound is measured in rule-table size and ordinary positive
thickness, rather than in the number of typed derivation nodes. -/
namespace P13.OneHole
open P11 P11.FixedTyping P11.FixedTyping.NullableBinaryCFG
open P11.FixedTyping.DirectWordRec FreeMonoid

variable {A S : Type*} [Semigroup S] [Fintype S] [Fintype A] [DecidableEq A] [DecidableEq S]

local instance : DecidableEq (Word A) := wordListDecEq
local instance : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
local instance : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))

theorem diagonal_evidence_rule_table (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (hF : FibreCondition K s) :
    ∃ c : ℕ, ∀ {N : Type*} [Fintype N] (R : RuleTable N A)
      (_ : R.raw.lang.Nonempty) (_ : PositiveWordSubst R.raw.lang s) {T : ℕ}
      (_ : 0<T) (_ : BinaryCFG.HasShort R.raw.retained.positive T),
      ∃ F σ, Characteristic (extendTyping s) R.raw.lang F ∧
        TxtExOn (executableMachine (extendTyping s)).hyp (executableMachine (extendTyping s)).lang R.raw.lang ∧
        SemanticLock (executableMachine (extendTyping s)).hyp (executableMachine (extendTyping s)).lang
          R.raw.lang σ ∧
        (∑ w ∈ F, (w.length+1))≤c*R.presentationSize^5*T^3 ∧
        (σ.map fun w => w.length+1).sum≤c*R.presentationSize^5*T^3 := by
  classical
  obtain ⟨c,hRep⟩ := diagonal_repThickness_rule_table K s onto hF
  let D := Fintype.card (WithOne S)^2
  refine ⟨(3*D+1)*(2*c+4),?_⟩
  intro N _ R hL hS T hT short
  let G := R.raw
  let v := R.presentationSize
  letI : Fintype G.Retained := Fintype.ofFinite _
  let J := G.refinement (extendTyping s)
  let U := repThickness (wordSubst_extendTyping hS)
  let reps : Representatives J (extendTyping s) U := shortestRepresentatives (wordSubst_extendTyping hS)
  let hJ : J.lang=G.lang := refinement_lang G _
  have hSub : WordSubst J.lang (extendTyping s) := hJ.symm ▸ wordSubst_extendTyping hS
  have hNonempty : J.lang.Nonempty := hJ.symm ▸ hL
  obtain ⟨E⟩ := P13.ShortExterior.typed_short_exteriors (s:=extendTyping s)
    (P13.ShortExterior.nullable_short_of_positive short)
  obtain ⟨F,σ,hF,hLearn,hLock,hFCost,hSCost⟩ :=
    P13.ShortExterior.executable_cost reps E (G.typed _).retained_productive hSub hNonempty
  have hV : 0<v := by
    obtain ⟨w,hw⟩ := hL
    obtain ⟨X,hX,p,_⟩ := hw
    have hlabel : 0<Fintype.card G.Retained := @Fintype.card_pos _ _ ⟨⟨X,⟨⟨p⟩,⟨X,hX,⟨.hole⟩⟩⟩⟩⟩
    exact hlabel.trans_le (retained_table_counts R).1
  have hLabel : Fintype.card G.Retained≤v := (retained_table_counts R).1
  have hRules : Fintype.card J.Production≤D*v := by
    have h := (refinement_rule_count (G:=G) (s:=extendTyping s)).trans
      (Nat.mul_le_mul_right D R.rule_count)
    simpa only [Nat.mul_comm D v] using h
  have hN : Fintype.card (G.TypedRetained (extendTyping s))≤D*v :=
    (label_count_of_productive (G.typed _).retained_productive).trans hRules
  let Q := v^4*T^3
  have hQ : 0<Q := Nat.mul_pos (pow_pos hV _) (pow_pos hT _)
  have hVT : v*T≤Q := by
    have h1 := Nat.pow_le_pow_right hV (show 1≤4 by decide)
    have h2 := Nat.pow_le_pow_right hT (show 1≤3 by decide)
    simpa only [pow_one] using Nat.mul_le_mul h1 h2
  have hU : U≤c*Q := by
    simpa only [U,Q,Nat.mul_assoc] using hRep R hS hT short
  have hFirst : 2*Fintype.card (G.TypedRetained (extendTyping s))+Fintype.card J.Production+1≤(3*D+1)*v := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  have hSecond : Fintype.card G.Retained*T+2*max 1 U+1≤(2*c+4)*Q := by
    have hm : max 1 U≤(c+1)*Q := by
      rw [Nat.add_mul,Nat.one_mul]
      exact max_le ((show 1≤Q from hQ).trans (Nat.le_add_left ..)) (hU.trans (Nat.le_add_right ..))
    have hK : Fintype.card G.Retained*T≤Q := (Nat.mul_le_mul_right _ hLabel).trans hVT
    have h2 := Nat.mul_le_mul_left 2 hm
    have he : (2*c+4)*Q=Q+2*((c+1)*Q)+Q := by ring
    rw [he]
    omega
  have hCost := Nat.mul_le_mul hFirst hSecond
  have he : (3*D+1)*v*((2*c+4)*Q)=(3*D+1)*(2*c+4)*v^5*T^3 := by
    dsimp only [Q]
    ring
  rw [he] at hCost
  rw [hJ] at hF hLearn hLock
  exact ⟨F,σ,hF,hLearn,hLock,hFCost.trans hCost,hSCost.trans hCost⟩

end P13.OneHole
