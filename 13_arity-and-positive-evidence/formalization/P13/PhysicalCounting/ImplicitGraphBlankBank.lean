import P13.PhysicalCounting.ImplicitGraphHeader
import P13.PhysicalCounting.DiagnosticBlankWorkspace

/-! Blank-start allocation for a virtual configuration graph. The
allocator depends on the original input length, not on the graph
vertices or bits. It leaves all registers zero except the original
length, even for empty input. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def implicitAllocScale (slope : ℕ) : ℕ := 6*(1+2*slope)
def implicitAllocShift (slack h : ℕ) : ℕ := 6*(h+2*(slack+1)+2)+4
def implicitAllocExtra (slope slack h : ℕ) : ℕ := implicitAllocScale slope+implicitAllocShift slack h
def implicitAllocPad (slope : ℕ) : ℕ := implicitAllocScale slope-1
def implicitAllocWidth (slope slack h N : ℕ) : ℕ :=
  Length.width N+implicitAllocExtra slope slack h+Length.width N*implicitAllocPad slope

def blankImplicitBank (slope slack h : ℕ) :=
  blankWorkspace (implicitAllocExtra slope slack h) (implicitAllocPad slope)

def blankImplicitExit (slope slack h : ℕ) :=
  blankWorkspaceExit (implicitAllocExtra slope slack h) (implicitAllocPad slope)

theorem implicit_input_bits_le_length (N : ℕ) : inputBits N≤Length.width N+1 := by
  have h := Length.fits_width N
  have hg : N+1<2^(Length.width N+1) := by
    rw [pow_succ]
    have hp := Nat.two_pow_pos (Length.width N)
    omega
  have hW : Length.width (N+1)=inputBits N := by
    simp [Length.width,inputBits]
  rw [←hW]
  exact Length.width_min hg

theorem implicit_alloc_width_formula (slope slack h N : ℕ) :
    implicitAllocWidth slope slack h N =
      implicitAllocScale slope*(Length.width N+1)+implicitAllocShift slack h := by
  have hp : 1 ≤ implicitAllocScale slope := by unfold implicitAllocScale; omega
  unfold implicitAllocWidth implicitAllocExtra implicitAllocPad
  let a := implicitAllocScale slope
  have heq : a=a-1+1 := (Nat.sub_add_cancel hp).symm
  have hh := congrArg (Length.width N * ·) heq
  change Length.width N*a=Length.width N*(a-1+1) at hh
  change Length.width N+(a+implicitAllocShift slack h)+Length.width N*(a-1)=
    a*(Length.width N+1)+implicitAllocShift slack h
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm a (Length.width N)]
  rw [Nat.mul_add,Nat.mul_one] at hh
  omega

theorem implicit_alloc_slope_fits (slope slack h N : ℕ) :
    slope<2^(implicitAllocWidth slope slack h N) := by
  rw [implicit_alloc_width_formula]
  have he : implicitAllocScale slope ≤ implicitAllocScale slope*(Length.width N+1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have ha : slope < implicitAllocScale slope := by unfold implicitAllocScale; omega
  exact (ha.trans_le (he.trans (Nat.le_add_right ..))).trans Nat.lt_two_pow_self

theorem implicit_allocate_fits (q N slope slack h : ℕ) (hq : q≤2^h) :
    let k := logarithmicCut slope slack N
    let W := implicitAllocWidth slope slack h N
    graphDfaWidth (width q N k)<W ∧ graphDfaBits (width q N k)<2^W ∧
      N+2<2^W ∧ k+1<W ∧ inputBits N<W ∧ q<2^W := by
  let k := logarithmicCut slope slack N
  let a := implicitAllocScale slope
  let d := implicitAllocShift slack h
  let W := implicitAllocWidth slope slack h N
  let n := inputBits N
  let bits := h+n+2*(slope*n+(slack+1))+2
  have hW : W=a*(Length.width N+1)+d := implicit_alloc_width_formula _ _ _ _
  have hSmall : a*n+d=6*bits+4 := by
    dsimp [a,d,implicitAllocScale,implicitAllocShift,bits]
    ring
  have hLe : 6*bits+4≤W := by
    rw [←hSmall,hW]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left a (implicit_input_bits_le_length N)) d
  have hB := implicit_graph_logarithmic_bank q N slope slack h hq
  change graphDfaWidth (width q N k)<6*bits+4 ∧
    graphDfaBits (width q N k)<2^(6*bits+4) ∧ N<2^(6*bits+4) at hB
  have hn : n<W := by unfold bits at hLe; omega
  have hk : k+1<W := by
    unfold bits at hLe
    have hkEq : k=slope*n+slack := rfl
    omega
  have hh : h<W := by unfold bits at hLe; omega
  exact ⟨hB.1.trans_le hLe,hB.2.1.trans_le (Nat.pow_le_pow_right (by decide) hLe),
    (inputBits_covers N).trans_lt (Nat.pow_lt_pow_right (by decide) hn),
    hk,hn,hq.trans_lt (Nat.pow_lt_pow_right (by decide) hh)⟩

theorem blank_implicit_bank_first {q c N : ℕ} (M : Program q c) (x : Fin N→Bool)
    (slope slack h : ℕ) (hq : q≤2^h) :
    let k := logarithmicCut slope slack N
    let W := implicitAllocWidth slope slack h N
    let cap := 128+128*W
    let i : Fin (N+2) := ⟨N+1,by omega⟩
    let A := blankImplicitBank slope slack h
    ∃ u ws as, ws.length=W ∧ Rows u 128 ws ∧ u diagnosticOrigin=marker ∧ u cap=marker ∧
      (∀ j : Fin 128, bankNumbers ws j=if j.val=0 then N else 0) ∧
      graphDfaWidth (width q N k)<W ∧ graphDfaBits (width q N k)<2^W ∧
      N+2<2^W ∧ k+1<W ∧ inputBits N<W ∧ M.initial.val<2^W ∧ q<2^W ∧
      FirstExit A x (blankImplicitExit slope slack h) (TwoTrack.initial A) as
        (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC
          (Wide.active (Wide.done false) i diagnosticOrigin u)))) ∧
      BoundedTrace A x cap (TwoTrack.initial A) as := by
  have hExtra : 0 < implicitAllocExtra slope slack h := by
    unfold implicitAllocExtra implicitAllocScale
    omega
  obtain ⟨u,ws,as,hLen,hRows,hL,hR,hBank,hExit,hTrace⟩ :=
    blank_workspace_first x (implicitAllocExtra slope slack h) (implicitAllocPad slope) hExtra
  obtain ⟨hWidth,hPayload,hInput,hWork,hBits,hQ⟩ := implicit_allocate_fits q N slope slack h hq
  exact ⟨u,ws,as,hLen,hRows,hL,hR,hBank,hWidth,hPayload,hInput,hWork,hBits,
    M.initial.isLt.trans hQ,hQ,hExit,hTrace⟩

end P13.Diagnostics.ReachabilityDFA
