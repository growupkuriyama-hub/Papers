import P13.PhysicalCounting.FleischerJackStandardEmitter
import P13.PhysicalCounting.DiagnosticStandardMachine
import P13.DiagnosticSupport.FleischerJackNonemptyAlphabet

/-! Actual accepting output of the fixed binary source writer
is a literal input to the independently verified standard target
diagnostic. The statement covers canonical DFA input for every
nonempty alphabet, even when the start state accepts. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open DiagnosticColumns

theorem standard_diagnostic_fj_nonempty_alphabet {n m : ℕ}
    (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) (hm : 0<m) :
    let F := tableFooterOf (by unfold fjStates; omega : 0<fjStates n) (FleischerJack.table d q₀ final)
    Reach (unboundedStep standardDiagnosticMachine (footerInput F))
      (unboundedStart standardDiagnosticMachine) none ↔ ¬FleischerJack.accepted d q₀ final := by
  let T := FleischerJack.table d q₀ final
  have hn : 0<n*n+1 := by omega
  have ha : 0<m*n+2 := by omega
  exact (standard_diagnostic_iff_capped _).trans
    ((validated_represented_footer (tableFooterOf hn T) (table_footer_valid hn ha T) T
      (table_footer_dense_prefix hn T)).trans
      (FleischerJack.table_condition_iff_empty_nonempty_alphabet d q₀ final hm))

theorem fj_emitted_target_polarity {n m : ℕ} (d : Fin n→Fin m→Fin n)
    (q₀ : Fin n) (final : Fin n→Bool) (hm : 0<m)
    (as : List (Fin 1)) (out : List Bool)
    (hA : read (unboundedStep fjStandardWriter.machine (dfaSourceInput d q₀ final))
      (unboundedStart fjStandardWriter.machine) as=none)
    (hO : emission (unboundedStep fjStandardWriter.machine (dfaSourceInput d q₀ final))
      (fjStandardWriter.outputAt (dfaSourceInput d q₀ final)) (unboundedStart fjStandardWriter.machine) as=out) :
    Reach (unboundedStep standardDiagnosticMachine (listInput out))
      (unboundedStart standardDiagnosticMachine) none ↔ ¬FleischerJack.accepted d q₀ final := by
  have hOut := ((fj_standard_emitter_exact d q₀ final).2 as).2 hA
  rw [hO] at hOut
  rw [hOut]
  exact standard_diagnostic_fj_nonempty_alphabet d q₀ final hm

/-- Each syntactically valid source DFA yields a polynomial-time
accepting output run on one fixed standard binary writer. All its
prefixes on that canonical input are logarithmically bounded, and
the actual target decides the stated polarity of the emitted bits.
For malformed source inputs no claim is made here. -/
theorem fj_physical_reduction_on_dfa {n m : ℕ} (d : Fin n→Fin m→Fin n)
    (q₀ : Fin n) (final : Fin n→Bool) (hm : 0<m) :
    let N := (encodeDfaSource d q₀ final).length
    let x := dfaSourceInput d q₀ final
    let M := fjStandardWriter
    let cap := preparedCap N
    let start := unboundedStart M.machine
    (∀ bs, Within M.machine x cap start bs) ∧
    cap+1≤2304*inputBits N+5890 ∧
    ∃ as out, as.length+1≤configurationCoefficient 2304 5890 fjStandardControl*(N+1)^(1+1+2304) ∧
      read (unboundedStep M.machine x) start as=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) start as=out ∧
      (Reach (unboundedStep standardDiagnosticMachine (listInput out)) (unboundedStart standardDiagnosticMachine) none ↔
        ¬FleischerJack.accepted d q₀ final) := by
  obtain ⟨⟨as,hT,_,hA,hO⟩,hAll⟩ := fj_standard_emitter_exact d q₀ final
  exact ⟨fun bs => (hAll bs).1,fj_standard_emitter_space _,as,_,hT,hA,hO,
    fj_emitted_target_polarity d q₀ final hm as _ hA hO⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
