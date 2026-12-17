import P11.LowerGeneralCFG
import P11.GeneralWordEvidence
import Mathlib.Tactic.Linarith

/-! Failure of the commutative-fibre condition forces exponentially
long representatives on finite four-form CFGs, not only on the
literal (unbinarized) witnesses. -/

namespace P11.FixedTyping.LowerEvidenceWitness

open FreeMonoid LowerCodeWords LowerWitnessGrammar NullableBinaryCFG
universe u
variable {A : Type u} {M : Type*} [Monoid M] {s : FreeMonoid A →* M} (C : CodeCertificate s)

set_option maxHeartbeats 1000000 in
theorem CodeCertificate.bin_rep_lower [Finite M] [Fintype A] [DecidableEq A]
    (n : ℕ) :
    ∃ (N : Type u) (fin : Fintype N) (R : RuleTable N A) (hS : WordSubst R.raw.lang s) (T : ℕ),
      letI := fin
      R.raw.lang = C.L n ∧ R.raw.HasShort T ∧
      R.presentationSize ≤ 8*((1+5*n)*(2*width C.a C.xi+3)) ∧
      T ≤ ((1+5*n)*(2*width C.a C.xi+3)) * (1+(2*n+1)*width C.a C.xi) ∧
      2^n ≤ repThickness hS := by
  let G := general C.a C.b C.xi n (.all n)
  let R := G.binaryTable
  have hg : G.lang = C.L n := (general_lang C.a C.b C.xi n (.all n) (show (NT.all n).depth ≤ n from le_rfl)).trans (C.full_grammar n)
  have hL : R.raw.lang = C.L n := G.binary_lang.trans hg
  have hS : WordSubst R.raw.lang s := hL ▸ C.full_wordSubst n
  let T := G.presentationSize * max 1 ((2*n+1)*width C.a C.xi)
  have hsize := (general_size C.a C.b C.xi n (.all n)).trans (C.grammar_bounds n).1
  have hT : R.raw.HasShort T :=
    G.binary_hasShort (hg ▸ ⟨C.longWord n,C.longWord_mem n⟩)
      (general_thickness C.same_length n (.all n))
  have hw : C.longWord n ∈ R.raw.lang := hL ▸ C.longWord_mem n
  obtain ⟨X,hX,p,hp⟩ := hw
  let q := p.annotate (s := s)
  have hq : ofList q.yield = C.longWord n := by simpa [q] using hp
  have hrch : (R.raw.typed s).Reach (X, s (ofList p.yield)) :=
    ⟨_, hX, ⟨.hole⟩⟩
  let Y : R.raw.TypedRetained s := ⟨_, ⟨⟨q⟩, hrch⟩⟩
  obtain ⟨w,hw,hwlen⟩ := repLength_spec hS Y
  have ht : s w = C.e := hw.1.trans ((congrArg s hp).trans (C.longWord_type n))
  have hdist := hw.2 (q.retain hrch)
  rw [Parse.retain_yield, hq, hL] at hdist
  have he := C.full_type_representative ht hdist
  refine ⟨G.Label,inferInstance,R,hS,T,hL,hT,
    G.binary_size_bound.trans (Nat.mul_le_mul_left _ hsize), ?_, ?_⟩
  · exact Nat.mul_le_mul hsize (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  · exact (C.longWord_exponential n).trans (he ▸ hwlen ▸ Finset.le_sup (Finset.mem_univ Y))

private theorem square_le_exp (m : ℕ) (hm : 4 ≤ m) : m*m ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    calc
      (m+1)*(m+1) ≤ (m*m)*2 := by nlinarith
      _ ≤ (2^m)*2 := Nat.mul_le_mul_right 2 ih
      _ = 2^(m+1) := (pow_succ ..).symm

private theorem exponential_escapes (b k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ b*(n+1)^k < 2^n := by
  let m := b+k+4
  let n := 2^m
  have hm : 4 ≤ m := by dsimp [m]; omega
  have hn : 0 < n := Nat.pow_pos (by decide)
  have hns : n+1 ≤ 2^(m+1) := by rw [pow_succ]; change n+1 ≤ n*2; omega
  have hex : b+(m+1)*k < n := by
    calc
      b+(m+1)*k ≤ m*(k+1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
        dsimp [m]
        omega
      _ < m*m := Nat.mul_lt_mul_of_pos_left (by dsimp [m]; omega) (by omega)
      _ ≤ n := square_le_exp _ hm
  refine ⟨n,hn,?_⟩
  calc
    b*(n+1)^k ≤ 2^b*(2^(m+1))^k :=
      Nat.mul_le_mul (Nat.lt_pow_self (by decide)).le (Nat.pow_le_pow_left hns k)
    _ = 2^(b+(m+1)*k) := by rw [pow_add (2:ℕ) b ((m+1)*k), pow_mul (2:ℕ) (m+1) k]
    _ < 2^n := Nat.pow_lt_pow_right (by decide) hex

private theorem size_quadratic (K n : ℕ) :
    8*((1+5*n)*(2*K+3)) + ((1+5*n)*(2*K+3))*(1+(2*n+1)*K) + 2
      ≤ (8*(5*(2*K+3)) + (5*(2*K+3))*(1+2*K) + 2)*(n+1)^2 := by
  have hl : 1+5*n ≤ 5*(n+1) := by omega
  have hr : 1+(2*n+1)*K ≤ (1+2*K)*(n+1) := by
    have h := Nat.mul_le_mul_right K (show 2*n+1 ≤ 2*(n+1) by omega)
    nlinarith only [h]
  have hs : (1+5*n)*(2*K+3) ≤ (5*(2*K+3))*(n+1) := by
    nlinarith only [Nat.mul_le_mul_right (2*K+3) hl]
  have hk : n+1 ≤ (n+1)^2 := by nlinarith
  have hprod := Nat.mul_le_mul hs hr
  have hlin := Nat.mul_le_mul_left 8 (hs.trans (Nat.mul_le_mul_left _ hk))
  have hz : 2 ≤ 2*(n+1)^2 := by nlinarith
  nlinarith only [hprod,hlin,hz]

variable {S : Type*} [Semigroup S]

local instance [Fintype S] : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))

/-- The quantitative negation of the representative bound in Theorem B.
The monomial majorants are cofinal among fixed polynomials on
nonnegative size and thickness. -/
theorem not_F_binary_rep_obstruction [Fintype S] [Fintype A]
    (K : MinimalIdeal S) (t : PosWord A →ₙ* S) (onto : Function.Surjective t)
    (hf : ¬ FibreCondition K t) (c d : ℕ) :
    ∃ (N : Type u) (fin : Fintype N) (R : RuleTable N A)
      (hS : PositiveWordSubst R.raw.lang t) (T : ℕ),
      letI := fin
      R.raw.lang.Nonempty ∧ R.raw.HasShort T ∧
      c*(R.presentationSize+T+2)^d < repThickness (wordSubst_extendTyping hS) := by
  classical
  obtain ⟨C⟩ := failure_of_F_certificate K t onto hf
  let w := width C.a C.xi
  let B := 8*(5*(2*w+3)) + (5*(2*w+3))*(1+2*w) + 2
  obtain ⟨n, _, hn⟩ := exponential_escapes (c*B^d) (2*d)
  obtain ⟨N,_,R,hW,T,hL,hT,hsize,hshort,hrep⟩ := C.bin_rep_lower n
  let hS : PositiveWordSubst R.raw.lang t := by
    intro x y hxy
    exact hW (by simp [hxy])
  refine ⟨N,inferInstance,R,hS,T,hL ▸ ⟨_, C.longWord_mem n⟩,hT,?_⟩
  have hq : R.presentationSize+T+2 ≤ B*(n+1)^2 :=
    (Nat.add_le_add_right (Nat.add_le_add hsize hshort) _).trans (size_quadratic w n)
  have hp := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hq d)
  rw [mul_pow, ← pow_mul, ← Nat.mul_assoc] at hp
  exact (hp.trans_lt hn).trans_le hrep


open DirectWordRec

/-- Every admissible set-driven operator fails any proposed uniform
polynomial budget if the commutative-fibre condition fails. This
quantifies over arbitrary hypothesis objects, not just the word
operator in the positive direction. -/
theorem not_F_no_uniform_characteristic [Fintype S] [Fintype A]
    (K : MinimalIdeal S) (t : PosWord A →ₙ* S) (onto : Function.Surjective t)
    (hf : ¬ FibreCondition K t) (c d : ℕ)
    {H : Type*} (op : Set (FreeMonoid A) → H) (language : H → Set (FreeMonoid A)) :
    ¬ ∀ {N : Type} [Fintype N] (G : GeneralCFG N A),
      G.lang.Nonempty → PositiveWordSubst G.lang t →
      ∀ T, G.HasShort T → ∃ F : Finset (FreeMonoid A),
      CharSample op language G.lang F ∧
      (∑ w ∈ F, datumCost w) ≤ c*(G.presentationSize+T+2)^d := by
  classical
  intro bound
  obtain ⟨C⟩ := failure_of_F_certificate K t onto hf
  let w := width C.a C.xi
  let B := 8*(5*(2*w+3)) + (5*(2*w+3))*(1+2*w) + 2
  obtain ⟨n, hn0, hn⟩ := exponential_escapes (c*B^d) (2*d)
  let G := general C.a C.b C.xi n (.all n)
  let G' := general C.a C.b C.xi n (.required n)
  let T := (2*n+1)*w
  have hg : G.lang = C.L n :=
    (general_lang C.a C.b C.xi n (.all n) le_rfl).trans (C.full_grammar n)
  have hg' : G'.lang = C.Lminus n := general_lang C.a C.b C.xi n (.required n) le_rfl
  have transfer {L : Set (FreeMonoid A)} (hS : WordSubst L (extendTyping t)) :
      PositiveWordSubst L t := by
    intro x y ht
    exact hS (by simp [ht])
  have hnL : G.lang.Nonempty := hg ▸ ⟨_, C.longWord_mem n⟩
  have hnL' : G'.lang.Nonempty := hg' ▸ C.nonempty_Lminus hn0
  have hs : PositiveWordSubst G.lang t := hg ▸ transfer (C.full_wordSubst n)
  have hs' : PositiveWordSubst G'.lang t := hg' ▸ transfer (C.reduced_wordSubst n)
  obtain ⟨F, hF, hcost⟩ := bound G hnL hs T (general_thickness C.same_length _ _)
  obtain ⟨F',hF',_⟩ := bound G' hnL' hs' T (general_thickness C.same_length _ _)
  rw [hg] at hF
  rw [hg'] at hF'
  have hforced : C.longWord n ∈ F := C.char_forced hF hF'
  let P := (1+5*n)*(2*w+3)
  have hp : G.presentationSize ≤ P :=
    (general_size C.a C.b C.xi n (.all n)).trans (C.grammar_bounds n).1
  have hP : 1 ≤ P := Nat.mul_pos (by omega) (by omega)
  have hPT := Nat.mul_le_mul hP (show T ≤ 1+T by omega)
  have hbudget : G.presentationSize+T+2 ≤ B*(n+1)^2 := by
    apply (size_quadratic w n).trans'
    dsimp only [T, P] at hp hPT ⊢
    omega
  have hpol := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbudget d)
  rw [mul_pow, ← pow_mul, ← Nat.mul_assoc] at hpol
  have hlong : 2^n ≤ (∑ w ∈ F, datumCost w) :=
    (C.longWord_exponential n).trans ((le_max_right 1 (C.longWord n).length).trans
      (Finset.single_le_sum (f := datumCost) (fun _ _ => Nat.zero_le _) hforced))
  exact (not_lt_of_ge (hlong.trans hcost)) (hpol.trans_lt hn)

end P11.FixedTyping.LowerEvidenceWitness
