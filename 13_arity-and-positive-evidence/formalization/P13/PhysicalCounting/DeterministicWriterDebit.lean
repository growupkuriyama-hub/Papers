import P13.PhysicalTerminalWriter

/-! Use the finite configuration bound for a verified deterministic
stream, rather than imposing a uniform local cost model on each phase. -/
namespace P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns

/-- The checked first return supplies an accepting output with a short
trace, and the cap holds on all prefixes. Every accepting trace
observes the same output. The original debit need not be uniform. -/
theorem WriterCall.deterministic_accept_small {q n cap d : ℕ} {W : SourceWriter q 1}
    {x : Fin n→Bool} {f : Fin q→Bool} {p u : Config q n} {out : List Bool}
    (h : WriterCall W x f cap d p u out) :
    let M := compileWriter (acceptWriter W f)
    let start := encode (mapConfig (leftPC (r:=1)) p)
    (∃ bs, bs.length+1≤P11.Complexity.WorkTape.size (controlSize (q+1)) n (2*cap+1) ∧
      Within M.machine x (2*cap+1) start bs ∧
      read (unboundedStep M.machine x) start bs=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) start bs=out) ∧
    (∀ bs, Within M.machine x (2*cap+1) start bs) ∧
    (∀ bs, read (unboundedStep M.machine x) start bs=none →
      emission (unboundedStep M.machine x) (M.outputAt x) start bs=out) := by
  obtain ⟨as,_,hSpace,hDone,hWord⟩ := h.accept_binary 0
  refine ⟨deterministic_short_output _ _ hSpace hDone hWord,?_,?_⟩
  · exact deterministic_within_all _ _ hSpace hDone
  · intro bs hAccept
    exact (deterministic_success_output_unique _ _ _ bs as hAccept hDone).trans hWord

theorem WriterCall.deterministic_accept_polynomial {q n cap d a b : ℕ}
    {W : SourceWriter q 1} {x : Fin n→Bool} {f : Fin q→Bool} {p u : Config q n} {out : List Bool}
    (h : WriterCall W x f cap d p u out)
    (hCap : 2*cap+1+1=a*Length.width n+b) :
    let M := compileWriter (acceptWriter W f)
    let start := encode (mapConfig (leftPC (r:=1)) p)
    ∃ bs, bs.length+1≤configurationCoefficient a b (controlSize (q+1))*(n+1)^(1+1+a) ∧
      Within M.machine x (2*cap+1) start bs ∧
      read (unboundedStep M.machine x) start bs=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) start bs=out := by
  obtain ⟨bs,hLen,hSpace,hDone,hWord⟩ := h.deterministic_accept_small.1
  exact ⟨bs,hLen.trans (finite_configuration_polynomial _ _ _ _ _ hCap),hSpace,hDone,hWord⟩

end P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput
