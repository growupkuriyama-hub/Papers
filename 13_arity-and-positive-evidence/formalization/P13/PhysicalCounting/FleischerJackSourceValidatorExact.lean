import P13.PhysicalCounting.FleischerJackSourceMissingSyntax

/-! The fixed bounded binary source validator is exact on every raw
input. Its language is not just a sound subset of canonical encodings. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide

def sourceAcceptVerdict : Source 1 2 := ⟨0,fun _ _ _ _ => .accept⟩

def rawSourceValidator := rawSourceValidatorThen sourceAcceptVerdict

def rawSourceValidatorMachine := compile rawSourceValidator

theorem source_accept_verdict_returns {N cap : ℕ} (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (h : b≤cap) :
    BankAccepts sourceAcceptVerdict x cap i b t := by
  refine ⟨[0],.cons h ?_,rfl⟩
  exact .nil (Nat.zero_le _)

theorem raw_source_validator_accepts_exact (raw : List Bool) :
    RawSourcePreparedAccepts rawSourceValidator raw ↔ (validateSourceFields raw).isSome=true := by
  cases hp : parseSourceFields raw with
  | none =>
    have hNo := raw_source_validator_rejects_missing sourceAcceptVerdict hp
    simpa [validateSourceFields,hp,rawSourceValidator] using hNo
  | some B =>
    obtain ⟨u,ws,j,_,_,_,_,_,_,_,_,_,_,hAccept⟩ := raw_source_validator_on_parse sourceAcceptVerdict hp
    have hCap : diagnosticOrigin≤128+128*diagnosticRegisterWidth (Length.width raw.length) := by
      unfold diagnosticOrigin
      omega
    have hYes := source_accept_verdict_returns (listInput raw) j diagnosticOrigin u hCap
    have he : RawSourcePreparedAccepts rawSourceValidator raw ↔ ValidSourceFields B :=
      hAccept.trans (and_iff_left hYes)
    by_cases hv : ValidSourceFields B <;> simp [validateSourceFields,hp,hv,he]

theorem raw_source_validator_binary_exact (raw : List Bool) :
    Accepts rawSourceValidatorMachine (listInput raw)
      (2*(128+128*diagnosticRegisterWidth (Length.width raw.length))+1) ↔
       ∃ (n m : ℕ) (_ : 0<m) (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool),
         raw=encodeDfaSource d q₀ final := by
  rw [accepts_iff_unbounded_within,rawSourceValidatorMachine,←encode_initial]
  have hc := bounded_compile_from_iff rawSourceValidator (listInput raw)
    (128+128*diagnosticRegisterWidth (Length.width raw.length)) (initial rawSourceValidator)
  exact hc.trans ((raw_source_validator_accepts_exact raw).trans (source_validator_exact_language raw))

end P13.Diagnostics.Indexed.PhysicalAdapter
