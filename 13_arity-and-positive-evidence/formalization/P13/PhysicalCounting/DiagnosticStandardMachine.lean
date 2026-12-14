import P13.PhysicalOpenGuest
import P13.PhysicalForcedPrefix
import P13.PhysicalCounting.DiagnosticRawValidated
import P13.LogspaceRuntime.WorkTapeStandardConnection

/-! A fixed standard binary machine for the exact diagnostic
language. The only unprotected prefix is its verified deterministic
blank allocator and the verified installation at its true boundary.
Thereafter every branch is fenced before a guest move. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.SpaceFence TwoTrack.CommandLoop
open TwoTrack.Counter (marker)
open DiagnosticColumns

abbrev workspaceCode := BlankWorkspaceControl 22 8

def workspaceReadyPC : Fin workspaceCode :=
  rightPC (rightPC (rightPC ((Wide.codec 128).symm (Wide.done false))))

def widthCountingContinuation := positiveWidthThen scanDiagnosticSuffix

def validatedVirtual :=
  link (singleChoice (blankShapeCheck 22 8) 2)
    (pad (Nat.le_succ _) widthCountingContinuation) (blankShapeExit 22 8)
    (guardPC shapeOK (fun _ => widthCountingContinuation.initial))

abbrev virtualControls {q c : ℕ} (_ : Source q c) := q

def validatedAllocationPC : Fin (virtualControls validatedVirtual) :=
  leftPC (leftPC (leftPC (leftPC workspaceReadyPC)))

def resumeValidatedPC : Fin (controlSize (virtualControls validatedVirtual)) :=
  (phaseCodec _).symm (aligned validatedAllocationPC)

def fencedDiagnosticSuffix :=
  link (singleChoice installFence 2) (guest (compile validatedVirtual)) installExit
    (fun _ => resumeValidatedPC)

def openAllocator := guest (compile (blankWorkspace 22 8))

def standardDiagnosticSource :=
  link (singleChoice openAllocator 2) fencedDiagnosticSuffix (alignedExit (blankWorkspaceExit 22 8))
    (fun _ => fencedDiagnosticSuffix.initial)

def standardDiagnosticMachine := compile standardDiagnosticSource

def standardDiagnosticCap (n : ℕ) : ℕ := 2*preparedCap n+1

theorem standard_diagnostic_cap_arithmetic (n : ℕ) :
    standardDiagnosticCap n+1=4608*Length.width n+11780 := by
  have h := prepared_cap_arithmetic n
  unfold standardDiagnosticCap
  omega

private theorem workspace_forced_prefix {N cap : ℕ} (x : Fin N→Bool)
    (t : ℕ→Symbol) (i : Fin (N+2)) (as : List (Fin 1))
    (hE : FirstExit (blankWorkspace 22 8) x (blankWorkspaceExit 22 8)
      (initial (blankWorkspace 22 8)) as (bankAt workspaceReadyPC i diagnosticOrigin t))
    (hB : BoundedTrace (blankWorkspace 22 8) x cap (initial (blankWorkspace 22 8)) as) :
    ForcedBefore validatedVirtual x cap (fun _ => false)
      (initial validatedVirtual) (bankAt validatedAllocationPC i diagnosticOrigin t) := by
  have h₀ := hE.forced_unique hB
  have h₁ := h₀.link_left threeFooterFields threeFooterExit (fun _ => threeFooterFields.initial)
  have h₂ := h₁.link_left footerProducts footerProductsExit (fun _ => footerProducts.initial)
  have h₃ := h₂.link_left shapeCheck shapeExit (fun _ => shapeCheck.initial)
  have h₄ : ForcedBefore (singleChoice (blankShapeCheck 22 8) 2) x cap (blankShapeExit 22 8)
      (initial (singleChoice (blankShapeCheck 22 8) 2))
      (bankAt (leftPC (leftPC (leftPC workspaceReadyPC))) i diagnosticOrigin t) := h₃.lift_choice
  have h₅ := h₄.link_left (pad (Nat.le_succ _) widthCountingContinuation) (fun _ => false)
    (guardPC shapeOK (fun _ => widthCountingContinuation.initial))
  exact (by
    convert h₅ using 1
    funext p
    cases h : finSumFinEquiv.symm p <;> simp [secondExit,h])

private theorem standard_setup {N : ℕ} (x : Fin N→Bool) :
    let cap := preparedCap N
    let bankCap := 128+128*diagnosticRegisterWidth (Length.width N)
    let i : Fin (N+2) := ⟨N+1,by omega⟩
    ∃ (t : ℕ→Symbol) (as bs : List (Fin 1)),
      let orig := bankAt validatedAllocationPC i diagnosticOrigin t
      let openBank := bankAt ((phaseCodec (virtualControls (blankWorkspace 22 8))).symm (aligned workspaceReadyPC))
        i (2*diagnosticOrigin) (openTape (pack t))
      let closedBank := bankAt 7 i (2*diagnosticOrigin) (fenceTape cap (pack t))
      FirstExit openAllocator x (alignedExit (blankWorkspaceExit 22 8)) (initial openAllocator) as openBank ∧
      BoundedTrace openAllocator x cap (initial openAllocator) as ∧
      FirstExit installFence x installExit (bankAt installFence.initial i (2*diagnosticOrigin) (openTape (pack t)))
        bs closedBank ∧
      BoundedTrace installFence x cap (bankAt installFence.initial i (2*diagnosticOrigin) (openTape (pack t))) bs ∧
      ForcedBefore validatedVirtual x bankCap (fun _ => false) (initial validatedVirtual) orig := by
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
  exact ⟨t,_,_,ho,hoB,hInstall,hInstallB,workspace_forced_prefix x t i as hE' hB⟩

theorem standard_diagnostic_all_branches {N : ℕ} (x : Fin N→Bool) (as : List (Fin 2)) :
    Within standardDiagnosticMachine x (standardDiagnosticCap N) (unboundedStart standardDiagnosticMachine) as := by
  let cap := preparedCap N
  let i : Fin (N+2) := ⟨N+1,by omega⟩
  obtain ⟨t,as₁,as₂,hInit,hInitB,hInstall,hInstallB,_⟩ := standard_setup x
  let R := fencedDiagnosticSuffix
  let S := guest (compile validatedVirtual)
  let p := encode (bankAt validatedAllocationPC i diagnosticOrigin t)
  have hp : workHead p≤cap := by
    change 2*diagnosticOrigin≤2*(128+128*diagnosticRegisterWidth (Length.width N))+1
    unfold diagnosticOrigin
    omega
  have allGuest (w : List (Fin 2)) : BoundedTrace S x cap (fenceConfig cap p) w :=
    fenced_all_traces (compile validatedVirtual) x cap p hp w
  have allAfter (w : List (Fin 2)) : BoundedTrace R x cap
      (bankAt R.initial i (2*diagnosticOrigin) (openTape (pack t))) w :=
    link_deterministic_all_traces installFence S installExit (fun _ => resumeValidatedPC) x
      hInstall hInstallB allGuest w
  have allSource (w : List (Fin 2)) : BoundedTrace standardDiagnosticSource x cap
      (initial standardDiagnosticSource) w :=
    link_deterministic_all_traces openAllocator R (alignedExit (blankWorkspaceExit 22 8))
      (fun _ => R.initial) x hInit hInitB allAfter w
  rw [standardDiagnosticMachine,←encode_initial]
  apply compile_all_prefixes
  intro w
  exact TwoTrack.CommandLoop.last_head (allSource w)

theorem standard_diagnostic_iff_capped {N : ℕ} (x : Fin N→Bool) :
    Reach (unboundedStep standardDiagnosticMachine x) (unboundedStart standardDiagnosticMachine) none ↔
      Accepts validatedFooterMachine x (preparedCap N) := by
  let cap := preparedCap N
  let W := 128+128*diagnosticRegisterWidth (Length.width N)
  let i : Fin (N+2) := ⟨N+1,by omega⟩
  obtain ⟨t,as₁,as₂,hInit,hInitB,hInstall,hInstallB,hPrefix⟩ := standard_setup x
  let R := fencedDiagnosticSuffix
  let S := guest (compile validatedVirtual)
  let prepared := bankAt validatedAllocationPC i diagnosticOrigin t
  let p := encode prepared
  have hp : workHead p≤cap := by
    change 2*diagnosticOrigin≤2*(128+128*diagnosticRegisterWidth (Length.width N))+1
    unfold diagnosticOrigin
    omega
  have hStd :
      Reach (unboundedStep standardDiagnosticMachine x) (unboundedStart standardDiagnosticMachine) none ↔
      ∃ as, Within standardDiagnosticMachine x (2*cap+1) (unboundedStart standardDiagnosticMachine) as ∧
        read (unboundedStep standardDiagnosticMachine x) (unboundedStart standardDiagnosticMachine) as=none := by
    exact ⟨fun ⟨as,h⟩ => ⟨as,standard_diagnostic_all_branches x as,h⟩,fun ⟨as,_,h⟩ => ⟨as,h⟩⟩
  have hBegin := compiled_deterministic_call_iff openAllocator R (alignedExit (blankWorkspaceExit 22 8))
    (fun _ => R.initial) x 0 hInit hInitB
  have hStd' :
      (∃ as, Within standardDiagnosticMachine x (2*cap+1) (unboundedStart standardDiagnosticMachine) as ∧
        read (unboundedStep standardDiagnosticMachine x) (unboundedStart standardDiagnosticMachine) as=none) ↔
      VirtualBoundedAccepts R x cap (bankAt R.initial i (2*diagnosticOrigin) (openTape (pack t))) := by
    rw [standardDiagnosticMachine,←encode_initial]
    exact hBegin
  have hRun := compiled_deterministic_call_iff installFence S installExit (fun _ => resumeValidatedPC)
    x 0 hInstall hInstallB
  have hSuffix := (bounded_compile_from_iff R x cap
    (bankAt R.initial i (2*diagnosticOrigin) (openTape (pack t)))).symm.trans hRun
  have hGuest : VirtualBoundedAccepts S x cap (fenceConfig cap p) ↔
      ∃ as, Within (compile validatedVirtual) x cap p as ∧
        read (unboundedStep (compile validatedVirtual) x) p as=none := by
    constructor
    · rintro ⟨as,_,h⟩
      exact ⟨as,(fenced_trace_accepts_iff _ x cap p hp as).mp h⟩
    · rintro ⟨as,hs,h⟩
      exact ⟨as,fenced_all_traces _ x cap p hp as,(fenced_trace_accepts_iff _ x cap p hp as).mpr ⟨hs,h⟩⟩
  have hOrig : Accepts validatedFooterMachine x cap ↔
      ∃ as, Within (compile validatedVirtual) x cap p as ∧
        read (unboundedStep (compile validatedVirtual) x) p as=none := by
    have hb := bounded_compile_accepts_iff validatedVirtual x W
    exact hb.trans ((hPrefix.accepts_iff 0).trans (bounded_compile_from_iff validatedVirtual x W prepared).symm)
  exact hStd.trans (hStd'.trans (hSuffix.trans (hGuest.trans hOrig.symm)))

theorem standard_diagnostic_exact (raw : List Bool) :
    Reach (unboundedStep standardDiagnosticMachine (listInput raw)) (unboundedStart standardDiagnosticMachine) none ↔
      ∃ F, encodeTableFooter F=raw ∧ ValidFooter F ∧
        ∃ d : Fin F.states→Fin F.alphabet→Fin F.states,
          DensePrefix (footerInput F) F.bits d ∧ TableCondition d :=
  (standard_diagnostic_iff_capped (listInput raw)).trans (validated_raw_exact raw)


theorem standard_diagnostic_space_logarithmic (n : ℕ) :
    standardDiagnosticCap n+1≤4608*inputBits n+11780 := by
  rw [standard_diagnostic_cap_arithmetic]
  have h : n<2^inputBits n := (show n<n+2 by omega).trans_le (inputBits_covers n)
  have h' := Length.width_min h
  omega

theorem standard_diagnostic_polynomial_witness {N : ℕ} (x : Fin N→Bool) :
    let M := standardDiagnosticMachine
    let q := controlSize (virtualControls standardDiagnosticSource)
    Reach (unboundedStep M x) (unboundedStart M) none ↔
      ∃ as, as.length+1≤configurationCoefficient 4608 11780 q * (N+1)^(1+1+4608) ∧
        Within M x (standardDiagnosticCap N) (unboundedStart M) as ∧
        read (unboundedStep M x) (unboundedStart M) as=none := by
  constructor
  · rintro ⟨as,h⟩
    have hB := standard_diagnostic_all_branches x as
    obtain ⟨bs,hLen,hSpace,hRead⟩ := shorten_within_accept _ x _ as hB h
    exact ⟨bs,hLen.trans (finite_configuration_polynomial _ _ _ 4608 11780
      (standard_diagnostic_cap_arithmetic N)),hSpace,hRead⟩
  · rintro ⟨as,_,_,h⟩
    exact ⟨as,h⟩

theorem standard_diagnostic_fleischer_jack {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n)
    (final : Fin n→Bool) (h₀ : final q₀=false) :
    let F := tableFooterOf (show 0<n*n+1 by omega) (FleischerJack.table d q₀ final)
    Reach (unboundedStep standardDiagnosticMachine (footerInput F)) (unboundedStart standardDiagnosticMachine) none ↔
      ¬FleischerJack.accepted d q₀ final :=
  (standard_diagnostic_iff_capped _).trans (validated_fleischer_jack_input d q₀ final h₀)

theorem standard_diagnostic_delayed_fleischer_jack {n m : ℕ} (d : Fin n→Fin m→Fin n)
    (q₀ : Fin n) (final : Fin n→Bool) :
    let F := tableFooterOf (show 0<(n+1)*(n+1)+1 by omega)
      (FleischerJack.table (FleischerJack.delayedTable d q₀) (FleischerJack.delayedStart n)
        (FleischerJack.delayedFinal final))
    Reach (unboundedStep standardDiagnosticMachine (footerInput F)) (unboundedStart standardDiagnosticMachine) none ↔
      ¬FleischerJack.accepted d q₀ final :=
  (standard_diagnostic_fleischer_jack (FleischerJack.delayedTable d q₀) (FleischerJack.delayedStart n)
    (FleischerJack.delayedFinal final) (FleischerJack.delayed_start_nonfinal final)).trans
      (not_congr (FleischerJack.delayed_accepts_iff d q₀ final))

end P13.Diagnostics.Indexed.PhysicalAdapter
