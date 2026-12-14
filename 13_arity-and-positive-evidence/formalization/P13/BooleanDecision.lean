import P13.BooleanNonzeroVectors
import P13.BooleanEffectiveCover
import P13.NativeOrdinaryCharacter

/-! Paper 13, Theorem 8.2. Under the two-hole promise, arbitrary
Boolean emptiness, inclusion and equivalence are decidable. The
implementation takes finite presentations with explicitly listed
alphabets and names, and checks the empty word independently. -/
namespace P13.BooleanComparison
open P11.FixedTyping P13.MCFG P13.Lower P13.Parikh P13.Collect
open P13.MCFG.TupleLearning.NativeLearner

variable {A I : Type*} {N S : I→Type*}
variable [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
variable [∀ i,Fintype (N i)] [∀ i,DecidableEq (N i)]
variable [∀ i,Semigroup (S i)] [∀ i,Fintype (S i)] [∀ i,DecidableEq (S i)]

def exponentFamily {d : ℕ} (u : Fin d→PosWord A) (G : ∀ i, CountedMCFG A (N i))
    (ls : ∀ i,Roster (N i) A) : Option I→List (LinearCode (Fin d→ℕ))
  | none => positiveCodes d
  | some i => computedCodes u (G i) (ls i)

def existsCombination (s : ∀ i,PosWord A→ₙ* S i) (letters : List A)
    (G : ∀ i,CountedMCFG A (N i)) (ls : ∀ i,Roster (N i) A)
    (emptyBit : I→Bool) (test : (I→Bool)→Bool) : Bool :=
  test emptyBit ||
    BooleanAutomata.existsAccepted (exponentFamily (comparisonBlocks s letters).get G ls)
      (fun x => x none && test (fun i => x (some i)))

omit [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [(i : I) → Fintype (N i)] [(i : I) → DecidableEq (N i)] in
theorem native_positive (G : CountedMCFG A (N i)) {w : Word A} (h : w∈G.lang) : w≠1 := by
  obtain ⟨t,rfl⟩ := h
  exact (t.eval (root G)).property

omit [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [(i : I) → Fintype (N i)] [(i : I) → DecidableEq (N i)] in
theorem empty_bit_exact (G : CountedMCFG A (N i)) (b : Bool) :
    (1 : Word A)∈withEmpty G.lang b ↔ b=true := by
  constructor
  · intro h
    rcases h with h|h
    · exact (native_positive G h rfl).elim
    · exact h.2
  · intro h
    exact .inr ⟨rfl,h⟩

omit [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [(i : I) → Fintype (N i)] [(i : I) → DecidableEq (N i)] in
theorem word_bit_exact (G : CountedMCFG A (N i)) (b : Bool) {w : Word A} (hw : w≠1) :
    w∈withEmpty G.lang b ↔ w∈G.lang :=
  ⟨fun h => h.elim id (fun h' => (hw h'.1).elim),Or.inl⟩

theorem boolean_decision_exact (s : ∀ i,PosWord A→ₙ* S i) (letters : List A) (all : ∀ a,a∈letters)
    (G : ∀ i,CountedMCFG A (N i)) (ls : ∀ i,Roster (N i) A)
    (emptyBit : I→Bool) (test : (I→Bool)→Bool)
    (promised : ∀ i,SubTwo (withEmpty (G i).lang (emptyBit i)) (s i)) :
    existsCombination s letters G ls emptyBit test=true ↔
      ∃ (w : Word A) (obs : I→Bool),
        (∀ i,obs i=true ↔ w∈withEmpty (G i).lang (emptyBit i)) ∧ test obs=true := by
  let u := (comparisonBlocks s letters).get
  let K := exponentFamily u G ls
  change (test emptyBit || BooleanAutomata.existsAccepted K
    (fun x => x none && test (fun i => x (some i))))=true ↔ _
  rw [Bool.or_eq_true,BooleanAutomata.existsVector_exact]
  constructor
  · rintro (ht | ⟨v,obs,hObs,ht⟩)
    · exact ⟨1,emptyBit,fun i => (empty_bit_exact (G i) (emptyBit i)).symm,ht⟩
    · simp only [Bool.and_eq_true] at ht
      obtain ⟨hP,hTest⟩ := ht
      have hn : exponentWord u v≠1 :=
        (exponent_ne_one u v).mpr ((positive_codes_exact v).mp ((hObs none).mp hP))
      refine ⟨exponentWord u v,fun i => obs (some i),fun i => ?_,hTest⟩
      rw [word_bit_exact (G i) (emptyBit i) hn,computed_codes_exact u (G i) (ls i) v]
      exact hObs (some i)
  · rintro ⟨w,obs,hObs,hT⟩
    by_cases hw : w=1
    · subst w
      have he : obs=emptyBit := funext fun i =>
        Bool.eq_iff_iff.mpr ((hObs i).trans (empty_bit_exact (G i) (emptyBit i)))
      exact .inl (he ▸ hT)
    · obtain ⟨v,hV⟩ := normalize_in_cover s letters all w
      have hP : exponentWord u v≠1 := by
        intro he
        have hm := (normalize_sound (commonTyping s) w).length_eq
        have hNormalized : familyNormalize s w=1 := by
          rw [←hV]
          exact he
        change w.length=(familyNormalize s w).length at hm
        rw [hNormalized,FreeMonoid.length_one] at hm
        exact hw (FreeMonoid.length_eq_zero.mp hm)
      let answer (i : Option I) : Bool := i.elim true obs
      refine .inr ⟨v,answer,fun i => ?_,by simp [answer,hT]⟩
      cases i with
      | none =>
        change true=true ↔ ∃ C∈positiveCodes _,C.accepts v
        rw [positive_codes_exact]
        exact ⟨fun _ => (exponent_ne_one u v).mp hP,fun _ => rfl⟩
      | some i =>
        change obs i=true ↔ ∃ C∈computedCodes u (G i) (ls i),C.accepts v
        rw [←computed_codes_exact,hObs]
        have hFinal := congrFun (familyNormalize_membership s _ promised w) i
        rw [←hV] at hFinal
        rw [hFinal]
        exact word_bit_exact (G i) (emptyBit i) hP

theorem boolean_empty_exact (s : ∀ i,PosWord A→ₙ* S i) (letters : List A) (all : ∀ a,a∈letters)
    (G : ∀ i,CountedMCFG A (N i)) (ls : ∀ i,Roster (N i) A)
    (emptyBit : I→Bool) (test : (I→Bool)→Bool)
    (promised : ∀ i,SubTwo (withEmpty (G i).lang (emptyBit i)) (s i)) :
    (!existsCombination s letters G ls emptyBit test)=true ↔
      ¬∃ (w : Word A) (obs : I→Bool),
        (∀ i,obs i=true ↔ w∈withEmpty (G i).lang (emptyBit i)) ∧ test obs=true := by
  rw [Bool.not_eq_true',←boolean_decision_exact s letters all G ls emptyBit test promised]
  exact Bool.eq_false_iff

end P13.BooleanComparison
