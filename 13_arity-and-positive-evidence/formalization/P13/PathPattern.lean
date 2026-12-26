import P13.OneHolePatternLength
import P13.PathSlot
import P13.EditionDec24
import P13.RuntimePolynomial

/-! Closing the path estimate on an actual shortest completion.
A slot test need not be a singleton: preserving a type preserves its test. -/
namespace P13.Completion
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.OneHole P13.Observation P11.FixedTyping.LocalPeriod P13.Transient
variable {A S : Type*} [Semigroup S] [Fintype S]

theorem path_pattern_length (I : MinimalIdeal S) (t : PosWord A →ₙ* S)
    (onto : Function.Surjective t) (hFC : FibreCondition I t) :
    ∃ U : ℕ, ∀ {Q : Type*} [Fintype Q] [DecidableEq Q] {J : BinaryCFG Q A}
      {X : Q} (p : Parse J X) (_ : X∈J.initial)
      (_ : SubOne J.lang t) {τ h : ℕ} (_ : ShortChoice J τ) (_ : 0<τ) (_ : p.height≤h)
      (pat : List (Atom A S)),
      Realizes t pat (FreeMonoid.ofList p.yield) →
      (∀ w∈J.lang, Realizes t pat w → p.yield.length≤w.length) →
      let Λ := (2*h+1)*τ
      p.yield.length≤pat.length*(1+U*(1+Λ+h*(Fintype.card Q)^2*Λ^3)) := by
  obtain ⟨U,hLocal⟩ := path_slot_length I t onto hFC
  refine ⟨U,?_⟩
  intro Q _ _ J X p hX hSub τ h short hτ hh pat happ hMin
  let Λ := (2*h+1)*τ
  let K := U*(1+Λ+h*(Fintype.card Q)^2*Λ^3)
  have bySlot (front tail : List (Atom A S)) (pre w post : Word A) (test : Set S)
      (hPat : pat=front++Atom.slot test::tail)
      (hWord : FreeMonoid.ofList p.yield=pre*w*post)
      (hF : Realizes t front pre) (hT : Realizes t tail post) (hW : passes t test w) :
      w.length≤K := by
    have hm' (v : Word A) (hv : v∈J.lang) (hFit : Realizes t (front++Atom.slot test::tail) v) :
        p.yield.length≤v.length := hMin v hv (hPat ▸ hFit)
    obtain ⟨hR,hOld,hCut,hWordMin⟩ :=
      shortest_completion_slot p hX short t hWord hF hT hW hm'
    have hMinSlot : SlotMinimum t J.lang
        (FreeMonoid.ofList (ParseChange.unchanged p pre.length (pre.length+w.length)).factor) := by
      rwa [slot_factor_eq p hWord]
    have hpos : 0<w.length := by
      obtain ⟨a,rfl,_⟩ := hW
      exact Nat.pos_of_ne_zero (mt FreeMonoid.length_eq_zero.mp a.property)
    have hBound := hLocal p hX hSub short hτ hh (Nat.lt_add_of_pos_right hpos) hR
      (fun d he => hCut d (he.symm ▸ hOld)) hMinSlot
    simpa only [K,Λ,Nat.add_sub_cancel_left] using hBound
  have accumulate {tail : List (Atom A S)} {r : Word A} (hR : Realizes t tail r) :
      ∀ (front : List (Atom A S)) (pre : Word A), pat=front++tail →
        FreeMonoid.ofList p.yield=pre*r → Realizes t front pre → r.length≤tail.length*(1+K) := by
    induction hR with
    | nil =>
      intro front pre hp hw hF
      simp
    | @letter a tail r hR ih =>
      intro front pre hp hw hF
      have ha := Realizes.letter a (Realizes.nil (t:=t))
      have hOne : Realizes t [Atom.letter a] (FreeMonoid.of a) := by simpa only [mul_one] using ha
      have hPat : pat=(front++[Atom.letter a])++tail := by simpa [List.append_assoc] using hp
      have hW : FreeMonoid.ofList p.yield=(pre*FreeMonoid.of a)*r := by rwa [mul_assoc]
      have hh := ih (front++[Atom.letter a]) (pre*FreeMonoid.of a) hPat hW (hF.concat hOne)
      simp only [FreeMonoid.length_mul,FreeMonoid.length_of,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    | @slot test a tail r ha hR ih =>
      intro front pre hp hw hF
      have hOne : Realizes t [Atom.slot test] a.val := by
        simpa only [mul_one] using Realizes.slot test a ha (Realizes.nil (t:=t))
      have hPat : pat=(front++[Atom.slot test])++tail := by simpa [List.append_assoc] using hp
      have hW : FreeMonoid.ofList p.yield=(pre*a.val)*r := by rwa [mul_assoc]
      have hLoc := bySlot front tail pre a.val r test hp hW hF hR ⟨a,rfl,ha⟩
      have hh := ih (front++[Atom.slot test]) (pre*a.val) hPat hW (hF.concat hOne)
      simp only [FreeMonoid.length_mul,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  exact accumulate happ [] (1 : Word A) rfl (one_mul (FreeMonoid.ofList p.yield)).symm Realizes.nil

end P13.Completion

namespace P13.EditionDec26
open P11 P11.FixedTyping P13.MCFG.TupleLearning.NativeLearner.Metered
open P13.MCFG.TupleLearning.Candidates P13.MCFG.TupleLearning.NativeLearner
open P13.MCFG.TupleLearning P13.MCFG
variable {A S : Type} [DecidableEq A] [Semigroup S] [DecidableEq S]

local instance wordEq : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

theorem tuple_update_polynomial (s : PosWord A →ₙ* S) {f : ℕ} (hf : 0<f) (R : ℕ) :
    ∃ c d : ℕ, ∀ (ds : List (Word A)) (x : Word A),
      let q := fun K w => ordinaryRun s K hf R w
      (OperatorTexts.Metered.update q (OperatorTexts.Metered.run q ds) x).steps≤
        c*(mass ds+x.length+1)^d := by
  obtain ⟨c,d,h⟩ := RuntimePolynomial.update_polynomial f R
  exact ⟨c,d,fun ds x => (OperatorTexts.Metered.ordinary_prefix_bound s hf R ds x).trans (h _ _)⟩

theorem word_update_polynomial (s : PosWord A →ₙ* S) :
    ∃ c d : ℕ, ∀ (ds : List (Word A)) (x : Word A),
      let q := fun K w => ordinaryRun s K (f:=1) (by decide) 2 w
      (OperatorTexts.Metered.update q (OperatorTexts.Metered.run q ds) x).steps≤
        c*(mass ds+x.length+1)^d := by
  obtain ⟨c,d,h⟩ := RuntimePolynomial.update_polynomial 1 2
  exact ⟨c,d,fun ds x => (EditionDec24.word_learner_update s ds x).trans (h _ _)⟩

end P13.EditionDec26
