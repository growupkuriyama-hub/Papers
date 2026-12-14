import P13.PhysicalCounting.FleischerJackSourceValidatorExact
import P13.PhysicalCounting.DiagnosticStandardMachine

/-! An unrestricted physical source recognizer. The common blank
allocator and installer force the initial path, then the fence
confines every branch of the actual source validation code. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open DiagnosticColumns
open TwoTrack TwoTrack.Wide
open TwoTrack.SpaceFence TwoTrack.CommandLoop
open TwoTrack.Counter (marker)

def rawSourceAllocationPC : Fin (virtualControls rawSourceValidator) :=
  leftPC (leftPC (leftPC (leftPC workspaceReadyPC)))

def resumeRawSourcePC : Fin (controlSize (virtualControls rawSourceValidator)) :=
  (phaseCodec _).symm (aligned rawSourceAllocationPC)

def fencedRawSourceSuffix :=
  link (singleChoice installFence 2) (guest (compile rawSourceValidator)) installExit
    (fun _ => resumeRawSourcePC)

def standardRawSourceRecognizer :=
  link (singleChoice openAllocator 2) fencedRawSourceSuffix (alignedExit (blankWorkspaceExit 22 8))
    (fun _ => fencedRawSourceSuffix.initial)

def standardRawSourceMachine := compile standardRawSourceRecognizer

def standardRawSourceCap (n : ℕ) : ℕ := 2*preparedCap n+1

theorem standard_raw_source_cap_arithmetic (n : ℕ) :
    standardRawSourceCap n+1=4608*Length.width n+11780 := by
  have h := prepared_cap_arithmetic n
  unfold standardRawSourceCap
  omega

private theorem raw_workspace_forced_prefix {N cap : ℕ} (x : Fin N→Bool)
    (t : ℕ→Symbol) (i : Fin (N+2)) (as : List (Fin 1))
    (hE : FirstExit (blankWorkspace 22 8) x (blankWorkspaceExit 22 8)
      (initial (blankWorkspace 22 8)) as (bankAt workspaceReadyPC i diagnosticOrigin t))
    (hB : BoundedTrace (blankWorkspace 22 8) x cap (initial (blankWorkspace 22 8)) as) :
    ForcedBefore rawSourceValidator x cap (fun _ => false)
      (initial rawSourceValidator) (bankAt rawSourceAllocationPC i diagnosticOrigin t) := by
  have h₀ := hE.forced_unique hB
  have h₁ := h₀.link_left fourDfaFields fourDfaFieldsExit (fun _ => fourDfaFields.initial)
  have h₂ := h₁.link_left sourceShapeBank.source sourceShapeBank.exit (fun _ => sourceShapeBank.source.initial)
  have h₃ := h₂.link_left sourceLengthDecision.source sourceLengthDecision.exit
    (fun _ => sourceLengthDecision.source.initial)
  have h₄ : ForcedBefore (singleChoice blankSourceLengthDecision 2) x cap blankSourceLengthExit
      (initial (singleChoice blankSourceLengthDecision 2))
      (bankAt (leftPC (leftPC (leftPC workspaceReadyPC))) i diagnosticOrigin t) := h₃.lift_choice
  let T := sourceNumericThen sourceAcceptVerdict
  have h₅ := h₄.link_left (pad (Nat.le_succ _) T) (fun _ => false)
    (guardPC (fun p => !blankSourceLengthBad p) (fun _ => T.initial))
  exact (by
    convert h₅ using 1
    funext p
    cases h : finSumFinEquiv.symm p <;> simp [secondExit,h])

private theorem standard_raw_source_setup {N : ℕ} (x : Fin N→Bool) :
    let cap := preparedCap N
    let bankCap := 128+128*diagnosticRegisterWidth (Length.width N)
    let i : Fin (N+2) := ⟨N+1,by omega⟩
    ∃ (t : ℕ→Symbol) (as bs : List (Fin 1)),
      let orig := bankAt rawSourceAllocationPC i diagnosticOrigin t
      let openBank := bankAt ((phaseCodec (virtualControls (blankWorkspace 22 8))).symm (aligned workspaceReadyPC))
        i (2*diagnosticOrigin) (openTape (pack t))
      let closedBank := bankAt 7 i (2*diagnosticOrigin) (fenceTape cap (pack t))
      FirstExit openAllocator x (alignedExit (blankWorkspaceExit 22 8)) (initial openAllocator) as openBank ∧
      BoundedTrace openAllocator x cap (initial openAllocator) as ∧
      FirstExit installFence x installExit (bankAt installFence.initial i (2*diagnosticOrigin) (openTape (pack t)))
        bs closedBank ∧
      BoundedTrace installFence x cap (bankAt installFence.initial i (2*diagnosticOrigin) (openTape (pack t))) bs ∧
      ForcedBefore rawSourceValidator x bankCap (fun _ => false) (initial rawSourceValidator) orig := by
  let i : Fin (N+2) := ⟨N+1,by omega⟩
  let rows := diagnosticRegisterWidth (Length.width N)
  let W := 128+128*rows
  let cap := preparedCap N
  have hCap : cap=2*W+1 := rfl
  obtain ⟨t,ws,as,hLen,hRows,hL,hR,_,hE,hB⟩ := blank_workspace_first x 22 8 (by decide)
  have hW : Length.width N+22+Length.width N*8=rows := by
    unfold rows diagnosticRegisterWidth; omega
  rw [hW] at hLen hR hB
  have hE' : FirstExit (blankWorkspace 22 8) x (blankWorkspaceExit 22 8)
      (initial (blankWorkspace 22 8)) as (bankAt workspaceReadyPC i diagnosticOrigin t) := hE
  obtain ⟨ho,hoB⟩ := open_compiled_first_exit (blankWorkspace 22 8) x (blankWorkspaceExit 22 8) hE' hB
  rw [encode_initial,open_config_start] at ho hoB
  have hc : 2*(diagnosticOrigin+1+128*ws.length)+1=cap := by rw [hLen,hCap]; rfl
  obtain ⟨hInstall,hInstallB⟩ := install_packed_bank_fence x i diagnosticOrigin t ws hL hRows (by rwa [hLen])
  rw [hc] at hInstall hInstallB
  exact ⟨t,_,_,ho,hoB,hInstall,hInstallB,raw_workspace_forced_prefix x t i as hE' hB⟩

theorem standard_raw_source_all_branches {N : ℕ} (x : Fin N→Bool) (as : List (Fin 2)) :
    Within standardRawSourceMachine x (standardRawSourceCap N) (unboundedStart standardRawSourceMachine) as := by
  let cap := preparedCap N
  let i : Fin (N+2) := ⟨N+1,by omega⟩
  obtain ⟨t,as₁,as₂,hInit,hInitB,hInstall,hInstallB,_⟩ := standard_raw_source_setup x
  let R := fencedRawSourceSuffix
  let S := guest (compile rawSourceValidator)
  let p := encode (bankAt rawSourceAllocationPC i diagnosticOrigin t)
  have hp : workHead p≤cap := by
    change 2*diagnosticOrigin≤2*(128+128*diagnosticRegisterWidth (Length.width N))+1
    unfold diagnosticOrigin
    omega
  have allGuest (w : List (Fin 2)) : BoundedTrace S x cap (fenceConfig cap p) w :=
    fenced_all_traces (compile rawSourceValidator) x cap p hp w
  have allAfter (w : List (Fin 2)) : BoundedTrace R x cap
      (bankAt R.initial i (2*diagnosticOrigin) (openTape (pack t))) w :=
    link_deterministic_all_traces installFence S installExit (fun _ => resumeRawSourcePC) x
      hInstall hInstallB allGuest w
  have allSource (w : List (Fin 2)) : BoundedTrace standardRawSourceRecognizer x cap
      (initial standardRawSourceRecognizer) w :=
    link_deterministic_all_traces openAllocator R (alignedExit (blankWorkspaceExit 22 8))
      (fun _ => R.initial) x hInit hInitB allAfter w
  rw [standardRawSourceMachine,←encode_initial]
  apply compile_all_prefixes
  intro w
  exact TwoTrack.CommandLoop.last_head (allSource w)

theorem standard_raw_source_iff_capped {N : ℕ} (x : Fin N→Bool) :
    Reach (unboundedStep standardRawSourceMachine x) (unboundedStart standardRawSourceMachine) none ↔
      Accepts rawSourceValidatorMachine x (preparedCap N) := by
  let cap := preparedCap N
  let W := 128+128*diagnosticRegisterWidth (Length.width N)
  let i : Fin (N+2) := ⟨N+1,by omega⟩
  obtain ⟨t,as₁,as₂,hInit,hInitB,hInstall,hInstallB,hPrefix⟩ := standard_raw_source_setup x
  let R := fencedRawSourceSuffix
  let S := guest (compile rawSourceValidator)
  let prepared := bankAt rawSourceAllocationPC i diagnosticOrigin t
  let p := encode prepared
  have hp : workHead p≤cap := by
    change 2*diagnosticOrigin≤2*(128+128*diagnosticRegisterWidth (Length.width N))+1
    unfold diagnosticOrigin
    omega
  have hStd :
      Reach (unboundedStep standardRawSourceMachine x) (unboundedStart standardRawSourceMachine) none ↔
      ∃ as, Within standardRawSourceMachine x (2*cap+1) (unboundedStart standardRawSourceMachine) as ∧
        read (unboundedStep standardRawSourceMachine x) (unboundedStart standardRawSourceMachine) as=none := by
    exact ⟨fun ⟨as,h⟩ => ⟨as,standard_raw_source_all_branches x as,h⟩,fun ⟨as,_,h⟩ => ⟨as,h⟩⟩
  have hBegin := compiled_deterministic_call_iff openAllocator R (alignedExit (blankWorkspaceExit 22 8))
    (fun _ => R.initial) x 0 hInit hInitB
  have hStd' :
      (∃ as, Within standardRawSourceMachine x (2*cap+1) (unboundedStart standardRawSourceMachine) as ∧
        read (unboundedStep standardRawSourceMachine x) (unboundedStart standardRawSourceMachine) as=none) ↔
      VirtualBoundedAccepts R x cap (bankAt R.initial i (2*diagnosticOrigin) (openTape (pack t))) := by
    rw [standardRawSourceMachine,←encode_initial]
    exact hBegin
  have hRun := compiled_deterministic_call_iff installFence S installExit (fun _ => resumeRawSourcePC)
    x 0 hInstall hInstallB
  have hSuffix := (bounded_compile_from_iff R x cap
    (bankAt R.initial i (2*diagnosticOrigin) (openTape (pack t)))).symm.trans hRun
  have hGuest : VirtualBoundedAccepts S x cap (fenceConfig cap p) ↔
      ∃ as, Within (compile rawSourceValidator) x cap p as ∧
        read (unboundedStep (compile rawSourceValidator) x) p as=none := by
    constructor
    · rintro ⟨as,_,h⟩
      exact ⟨as,(fenced_trace_accepts_iff _ x cap p hp as).mp h⟩
    · rintro ⟨as,hs,h⟩
      exact ⟨as,fenced_all_traces _ x cap p hp as,(fenced_trace_accepts_iff _ x cap p hp as).mpr ⟨hs,h⟩⟩
  have hOrig : Accepts rawSourceValidatorMachine x cap ↔
      ∃ as, Within (compile rawSourceValidator) x cap p as ∧
        read (unboundedStep (compile rawSourceValidator) x) p as=none := by
    have hb := bounded_compile_accepts_iff rawSourceValidator x W
    exact hb.trans ((hPrefix.accepts_iff 0).trans (bounded_compile_from_iff rawSourceValidator x W prepared).symm)
  exact hStd.trans (hStd'.trans (hSuffix.trans (hGuest.trans hOrig.symm)))


theorem standard_raw_source_exact (raw : List Bool) :
    Reach (unboundedStep standardRawSourceMachine (listInput raw)) (unboundedStart standardRawSourceMachine) none ↔
      ∃ (n m : ℕ) (_ : 0<m) (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool),
        raw=encodeDfaSource d q₀ final :=
  (standard_raw_source_iff_capped (listInput raw)).trans (raw_source_validator_binary_exact raw)

theorem standard_raw_source_space_logarithmic (n : ℕ) :
    standardRawSourceCap n+1≤4608*inputBits n+11780 := by
  rw [standard_raw_source_cap_arithmetic]
  have h : n<2^inputBits n := (show n<n+2 by omega).trans_le (inputBits_covers n)
  have h' := Length.width_min h
  omega

theorem standard_raw_source_polynomial_witness {N : ℕ} (x : Fin N→Bool) :
    let M := standardRawSourceMachine
    let q := controlSize (virtualControls standardRawSourceRecognizer)
    Reach (unboundedStep M x) (unboundedStart M) none ↔
      ∃ as, as.length+1≤configurationCoefficient 4608 11780 q * (N+1)^(1+1+4608) ∧
        Within M x (standardRawSourceCap N) (unboundedStart M) as ∧
        read (unboundedStep M x) (unboundedStart M) as=none := by
  constructor
  · rintro ⟨as,h⟩
    have hB := standard_raw_source_all_branches x as
    obtain ⟨bs,hLen,hSpace,hRead⟩ := shorten_within_accept _ x _ as hB h
    exact ⟨bs,hLen.trans (finite_configuration_polynomial _ _ _ 4608 11780
      (standard_raw_source_cap_arithmetic N)),hSpace,hRead⟩
  · rintro ⟨as,_,_,h⟩
    exact ⟨as,h⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
