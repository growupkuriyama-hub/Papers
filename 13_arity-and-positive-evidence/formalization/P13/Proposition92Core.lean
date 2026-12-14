import P13.PhysicalCounting.FleischerJackTotalRawWriter

/-! The two paper-specific complexity obligations at the interface of
Proposition 9.2. This module never takes the transformation criterion or
the correctness of its reduction as a hypothesis. It does not use an
axiom for DFA-emptiness completeness. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open DiagnosticColumns

/-- Binary encodings with valid dimensions that pass the positive test.
Malformed encodings are not accepted. -/
def RawPositiveTyping (word : List Bool) : Prop :=
  ∃ F, encodeTableFooter F=word ∧ ValidFooter F ∧
    ∃ d : Fin F.states→Fin F.alphabet→Fin F.states,
      DensePrefix (footerInput F) F.bits d ∧ TableCondition d

/-- Ordinary nondeterministic work-tape acceptance, with a fixed program
and an affine logarithmic bound at every prefix of every trace. -/
def FixedLogspaceRecognizer (P : List Bool→Prop) : Prop :=
  ∃ q c slope shift : ℕ, ∃ M : Program q c,
    ∀ word : List Bool,
      let x := listInput word
      let initial := unboundedStart M
      (∀ as, Within M x (slope*inputBits word.length+shift) initial as) ∧
      (Reach (unboundedStep M x) initial none ↔ P word)

/-- One deterministic standard binary transducer on all raw inputs.
The observable output language, not just reachability of its exit,
must agree with the source verdict. -/
def FixedLogspaceTransducer (P Q : List Bool→Prop) : Prop :=
  ∃ q slope shift : ℕ, ∃ W : BinaryWriter q 1,
    ∀ word : List Bool,
      let x := listInput word
      let initial := unboundedStart W.machine
      (∀ as, Within W.machine x (slope*inputBits word.length+shift) initial as) ∧
      (∃ as, read (unboundedStep W.machine x) initial as=none) ∧
      (∀ as, read (unboundedStep W.machine x) initial as=none →
        (Q (emission (unboundedStep W.machine x) (W.outputAt x) initial as) ↔ P word))

/-- The positive side is in the stated machine model directly: the
actual counting recognizer supplies membership without invoking a
black-box complement closure result. -/
theorem raw_positive_typing_in_logspace :
    FixedLogspaceRecognizer RawPositiveTyping := by
  refine ⟨_,_,4608,11780,standardDiagnosticMachine,?_⟩
  intro word
  let x := listInput word
  exact ⟨fun as => (standard_diagnostic_all_branches x as).mono
      (Nat.le_of_succ_le (standard_diagnostic_space_logarithmic word.length)),
    standard_diagnostic_exact word⟩

/-- Exact hardness transfer from DFA emptiness, including malformed
source strings and every accepting trace of the single transducer. -/
theorem raw_dfa_emptiness_reduces_to_positive_typing :
    FixedLogspaceTransducer RawEmptyDfa RawPositiveTyping := by
  refine ⟨_,2304,5890,totalizedStandardDfaWriter,?_⟩
  intro word
  obtain ⟨hSpace,hCap,as,out,_,hAccept,hOut,hTarget⟩ := totalized_dfa_reduction_all_raw word
  refine ⟨fun bs => (hSpace bs).mono (Nat.le_of_succ_le hCap),⟨as,hAccept⟩,?_⟩
  intro bs hb
  let W := totalizedStandardDfaWriter
  let x := listInput word
  let init := unboundedStart (n:=word.length) W.machine
  have h : emission (unboundedStep W.machine x) (W.outputAt x) init bs=out :=
    (deterministic_success_output_unique W x init bs as hb hAccept).trans hOut
  change RawPositiveTyping (emission (unboundedStep W.machine x) (W.outputAt x) init bs) ↔ _
  rw [h]
  exact (standard_diagnostic_exact out).symm.trans hTarget

theorem proposition_9_2_core :
    FixedLogspaceRecognizer RawPositiveTyping ∧
      FixedLogspaceTransducer RawEmptyDfa RawPositiveTyping :=
  ⟨raw_positive_typing_in_logspace,raw_dfa_emptiness_reduces_to_positive_typing⟩


/-- Standard hardness is stated over the same explicit machine interface.
It is kept separate from the paper-specific certificate. -/
def FixedLogspaceHard (P : List Bool→Prop) : Prop :=
  ∀ L : List Bool→Prop, FixedLogspaceRecognizer L → FixedLogspaceTransducer L P

def FixedLogspaceComplete (P : List Bool→Prop) : Prop :=
  FixedLogspaceRecognizer P ∧ FixedLogspaceHard P

/-- The statement-level complexity conclusion, relative only to the
standard completeness premise for the literal DFA codec and closure
of deterministic logarithmic-space reductions under composition. -/
theorem proposition_9_2_relative
    (dfaHard : FixedLogspaceHard RawEmptyDfa)
    (comp : ∀ P Q R, FixedLogspaceTransducer P Q → FixedLogspaceTransducer Q R →
      FixedLogspaceTransducer P R) :
    FixedLogspaceComplete RawPositiveTyping := by
  refine ⟨raw_positive_typing_in_logspace,?_⟩
  intro L recog
  exact comp L RawEmptyDfa RawPositiveTyping (dfaHard L recog)
    raw_dfa_emptiness_reduces_to_positive_typing

end P13.Diagnostics.Indexed.PhysicalAdapter
