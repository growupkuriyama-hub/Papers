import P13.Proposition92Core

/-! The independent standard hardness step does not need a second
generic inductive-counting machine. If the actual configuration graph
writer reduces rejection to DFA emptiness, a single virtual-input
composition framework (with recognizer and transducer outputs) is
enough. The membership recognizer used here is already physical. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

theorem dfa_emptiness_hard_of_nonacceptance_compiler
    (compile : ∀ P : List Bool→Prop, FixedLogspaceRecognizer P →
      FixedLogspaceTransducer (fun w => ¬P w) RawEmptyDfa)
    (preimage : ∀ P Q, FixedLogspaceTransducer P Q → FixedLogspaceRecognizer Q →
      FixedLogspaceRecognizer P)
    (compose : ∀ P Q R, FixedLogspaceTransducer P Q → FixedLogspaceTransducer Q R →
      FixedLogspaceTransducer P R) :
    FixedLogspaceHard RawEmptyDfa := by
  intro P hP
  have hComplement : FixedLogspaceRecognizer (fun w => ¬P w) :=
    preimage _ _ (compose _ _ _ (compile P hP) raw_dfa_emptiness_reduces_to_positive_typing)
      raw_positive_typing_in_logspace
  have hDbl : FixedLogspaceTransducer (fun w => ¬¬P w) RawEmptyDfa := compile _ hComplement
  classical
  have he : (fun w => ¬¬P w)=P := funext (fun w => propext not_not)
  exact he ▸ hDbl

theorem proposition_9_2_of_nonacceptance_compiler
    (compile : ∀ P : List Bool→Prop, FixedLogspaceRecognizer P →
      FixedLogspaceTransducer (fun w => ¬P w) RawEmptyDfa)
    (preimage : ∀ P Q, FixedLogspaceTransducer P Q → FixedLogspaceRecognizer Q →
      FixedLogspaceRecognizer P)
    (compose : ∀ P Q R, FixedLogspaceTransducer P Q → FixedLogspaceTransducer Q R →
      FixedLogspaceTransducer P R) :
    FixedLogspaceComplete RawPositiveTyping :=
  proposition_9_2_relative (dfa_emptiness_hard_of_nonacceptance_compiler compile preimage compose) compose

end P13.Diagnostics.Indexed.PhysicalAdapter
