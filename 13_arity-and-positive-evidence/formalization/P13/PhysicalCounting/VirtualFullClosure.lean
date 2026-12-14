import P13.PhysicalCounting.VirtualBlankFinish
import P13.PhysicalCounting.ImplicitGraphWriter

/-! The two standard logspace closures required by Proposition 9.2,
proved for the fixed blank binary work-tape model. The virtual input
is recomputed, never supplied as an oracle or saved in full. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.WriteOnlyOutput
open P13.Diagnostics.ReachabilityDFA
set_option maxRecDepth 12000

def closedComposition {p q c : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c) (a s d e : ℕ) :=
  let R := composedBoot A B a s d e
  compileWriter (bootedWriter R.code R.stop (composedSource A B))

def spaceSlope (a d : ℕ) := 256*allocScale a d
def spaceShift (p q a s d e : ℕ) := 257+256*(allocScale a d+allocShift p q s d e)

theorem composed_space_bound (p q a s d e N : ℕ) :
    2*(diagnosticOrigin+1+128*allocWidth p q a s d e N)+1≤
      spaceSlope a d * inputBits N + spaceShift p q a s d e := by
  have he : Length.width N ≤ inputBits N :=
    Length.width_min ((show N<N+2 by omega).trans_le (inputBits_covers N))
  rw [alloc_width_formula]
  calc
    _ = spaceSlope a d*Length.width N+spaceShift p q a s d e := by
      unfold spaceSlope spaceShift diagnosticOrigin
      ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _

def SuccessfulOutput {q c n : ℕ} (W : BinaryWriter q c) (x : Fin n→Bool) (out : List Bool) : Prop :=
  ∃ as, read (unboundedStep W.machine x) (unboundedStart W.machine) as=none ∧
    emission (unboundedStep W.machine x) (W.outputAt x) (unboundedStart W.machine) as=out

set_option maxHeartbeats 2700000 in
theorem composed_binary_contract {p q c N : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c) (default : Fin c)
    (a s d e : ℕ) (x : Fin N→Bool) (out : List Bool)
    (hSpaceA : ∀ as, Within A.machine x (a*inputBits N+s) (unboundedStart A.machine) as)
    (hSpaceB : ∀ as, Within B.machine (listInput out) (d*inputBits out.length+e) (unboundedStart B.machine) as)
    (hOutput : SuccessfulOutput A x out) :
    let U := closedComposition A B a s d e
    (∀ as, Within U.machine x (spaceSlope a d * inputBits N+spaceShift p q a s d e) (unboundedStart U.machine) as) ∧
    (Reach (unboundedStep U.machine x) (unboundedStart U.machine) none ↔
       Reach (unboundedStep B.machine (listInput out)) (unboundedStart B.machine) none) ∧
    (∀ word, SuccessfulOutput B (listInput out) word → SuccessfulOutput U x word) := by
  let W := allocWidth p q a s d e N
  let b := diagnosticOrigin
  let k := downLimit p a s d e N
  let boot := composedBoot A B a s d e
  let R := boot.code
  let start := initial (n:=N) R
  let stop := boot.stop
  let C := composedSource A B
  let U := bootedWriter R stop C
  let cap := b+1+128*W
  obtain ⟨rep,hT,hOut⟩ := hOutput
  obtain ⟨rep',word,hT',hO',_,hLen,hUnique⟩ := deterministic_total_output A x hSpaceA ⟨rep,hT⟩
  have hEq := (hUnique rep hT).symm.trans hOut
  rw [hEq] at hLen
  have hBig : ∀ as, Within B.machine (listInput out) k (unboundedStart B.machine) as :=
    fun as => (hSpaceB as).mono (down_limit_bounds hLen)
  obtain ⟨u,ws,pc,as,hE,hS,hR,hMeta,hState⟩ := composed_boot_first A B a s d e x out hSpaceA rep hT hOut
  have hOk := allocation_ok p q a s d e N
  have hP := prepared_composition (p:=p) (q:=q) (c:=c) A B default x out
    (B.machine.initial,0,(0 : Fin (k+1)),0) u ws hR hMeta hState hOk.upstreamFits hOk.downstreamFits
    hOk.replayFits.le hOk.upstreamControlFits hOk.downstreamControlFits hSpaceA rep hT hOut
  have hResume : resumeConfig (fun _ : Fin _ => C.machine.initial) (alignedAt pc (0 : Fin (N+2)) (b+1) u)=
      composedEntry A B b u := (composed_entry_at A B b u).symm
  have hC : SourceContract U x cap (TwoTrack.initial U.machine)
      (PackedWrites B (listInput out) (some (some (B.machine.initial,0,(0 : Fin (k+1)),0)))) := by
    change SourceContract (bootedWriter R stop C) x cap (mapConfig leftPC start) _
    apply attach_source_contract R stop C x default _ hE hS
    rwa [hResume]
  have hStart : encode (initial U.machine : Config _ N)=unboundedStart (compileWriter U).machine := encode_initial U.machine
  have hAll := compile_all_prefixes U.machine x (initial U.machine) hC.1
  have hBound := composed_space_bound p q a s d e N
  have hMacroBound (bs : List (Fin c)) :
      Within (compileWriter U).machine x (2*cap+1) (unboundedStart (compileWriter U).machine) bs := by
    rw [←hStart]
    exact hAll bs
  refine ⟨fun bs => (hMacroBound bs).mono hBound,?_,?_⟩
  · constructor
    · rintro ⟨bs,hAccept⟩
      let produced := emission (unboundedStep (compileWriter U).machine x) ((compileWriter U).outputAt x)
        (unboundedStart (compileWriter U).machine) bs
      have hAccept' : read (unboundedStep (compileWriter U).machine x) (unboundedStart (compileWriter U).machine) bs=none := hAccept
      rw [←hStart] at hAccept'
      have hy := (binary_output_accepts_iff U x (initial U.machine) produced).mp
        ⟨bs,hAccept',by rw [hStart]⟩
      obtain ⟨word,hWord⟩ := hC.2.1 ⟨_,hy.choose_spec.1⟩
      obtain ⟨as,hD,_⟩ := (packed_writes_exact B (listInput out) k hBig word).mp hWord
      exact ⟨as,hD⟩
    · rintro ⟨bs,hAccept⟩
      let word := emission (unboundedStep B.machine (listInput out)) (B.outputAt (listInput out))
        (unboundedStart B.machine) bs
      have hWord := (packed_writes_exact B (listInput out) k hBig word).mpr ⟨bs,hAccept,rfl⟩
      obtain ⟨as,hA,hOutput⟩ := hC.2.2 word hWord
      obtain ⟨ws,hS,_⟩ := (binary_output_accepts_iff U x (initial U.machine) word).mpr ⟨as,hA,hOutput⟩
      exact ⟨ws,by rwa [hStart] at hS⟩
  · intro word hProof
    have hWord := (packed_writes_exact B (listInput out) k hBig word).mpr hProof
    obtain ⟨as,hA,hO⟩ := hC.2.2 word hWord
    obtain ⟨ws,hS,hOutput⟩ := (binary_output_accepts_iff U x (initial U.machine) word).mpr ⟨as,hA,hO⟩
    exact ⟨ws,by rwa [hStart] at hS,by rwa [hStart] at hOutput⟩

theorem deterministic_logspace_compose (P Q R : List Bool→Prop)
    (hPQ : FixedLogspaceTransducer P Q) (hQR : FixedLogspaceTransducer Q R) :
    FixedLogspaceTransducer P R := by
  obtain ⟨p,a,s,A,hA⟩ := hPQ
  obtain ⟨q,d,e,B,hB⟩ := hQR
  let U := closedComposition A B a s d e
  refine ⟨_,spaceSlope a d,spaceShift p q a s d e,U,?_⟩
  intro input
  obtain ⟨rep,hRep⟩ := (hA input).2.1
  let out := emission (unboundedStep A.machine (listInput input)) (A.outputAt (listInput input))
    (unboundedStart A.machine) rep
  have hPQ' : Q out ↔ P input := (hA input).2.2 rep hRep
  obtain ⟨repB,hRepB⟩ := (hB out).2.1
  let result := emission (unboundedStep B.machine (listInput out)) (B.outputAt (listInput out))
    (unboundedStart B.machine) repB
  have hQR' : R result ↔ Q out := (hB out).2.2 repB hRepB
  obtain ⟨hAll,_,hSuccess⟩ := composed_binary_contract A B 0 a s d e (listInput input) out
    (hA input).1 (hB out).1 ⟨rep,hRep,rfl⟩
  obtain ⟨ws,hAccept,hOutput⟩ := hSuccess result ⟨repB,hRepB,rfl⟩
  refine ⟨hAll,⟨ws,hAccept⟩,?_⟩
  intro bs hbs
  rw [(deterministic_success_output_unique U (listInput input) _ bs ws hbs hAccept).trans hOutput]
  exact hQR'.trans hPQ'

private theorem impossible_choice {q N : ℕ} (M : Program q 0) (x : Fin N→Bool) :
    ¬Reach (unboundedStep M x) (unboundedStart M) none := by
  rintro ⟨as,ha⟩
  cases as with
  | nil => cases ha
  | cons a as => exact a.elim0

private def rejectAll : Program 1 1 := ⟨0,fun _ _ _ _ => .reject⟩

private theorem rejects_space {N : ℕ} (x : Fin N→Bool) (as : List (Fin 1)) :
    Within rejectAll x 0 (unboundedStart rejectAll) as ∧
    read (unboundedStep rejectAll x) (unboundedStart rejectAll) as≠none := by
  have hH (bs : List (Fin 1)) :
      Within rejectAll x 0 (some none) bs ∧ read (unboundedStep rejectAll x) (some none) bs≠none := by
    induction bs with
    | nil => exact ⟨.nil trivial,by simp⟩
    | cons b bs ih => exact ⟨.cons trivial ih.1,ih.2⟩
  cases as with
  | nil => exact ⟨.nil (show (0:ℕ)<1 by omega),by simp [read_nil,unboundedStart]⟩
  | cons a as => exact ⟨.cons (show (0:ℕ)<1 by omega) (hH as).1,(hH as).2⟩

theorem logspace_recognizer_preimage (P Q : List Bool→Prop)
    (hPQ : FixedLogspaceTransducer P Q) (hQ : FixedLogspaceRecognizer Q) :
    FixedLogspaceRecognizer P := by
  obtain ⟨p,a,s,A,hA⟩ := hPQ
  obtain ⟨q,c,d,e,B,hB⟩ := hQ
  by_cases h : c=0
  · subst c
    refine ⟨1,1,0,0,rejectAll,?_⟩
    intro input
    refine ⟨fun as => (by simpa only [Nat.zero_mul,Nat.zero_add] using (rejects_space (listInput input) as).1),?_⟩
    constructor
    · rintro ⟨as,hAccept⟩
      exact ((rejects_space (listInput input) as).2 hAccept).elim
    · intro hp
      obtain ⟨rep,hRep⟩ := (hA input).2.1
      let out := emission (unboundedStep A.machine (listInput input)) (A.outputAt (listInput input))
        (unboundedStart A.machine) rep
      have hQ' : Q out := ((hA input).2.2 rep hRep).mpr hp
      exact (impossible_choice B (listInput out) ((hB out).2.mpr hQ')).elim
  · let W : BinaryWriter q c := ⟨B,fun _ _ _ _ => none⟩
    let D := closedComposition A W a s d e
    let chosen : Fin c := ⟨0,Nat.pos_of_ne_zero h⟩
    refine ⟨_,c,spaceSlope a d,spaceShift p q a s d e,D.machine,?_⟩
    intro input
    obtain ⟨rep,hRep⟩ := (hA input).2.1
    let out := emission (unboundedStep A.machine (listInput input)) (A.outputAt (listInput input))
      (unboundedStart A.machine) rep
    obtain ⟨hAll,hAccept,_⟩ := composed_binary_contract A W chosen a s d e (listInput input) out
      (hA input).1 (hB out).1 ⟨rep,hRep,rfl⟩
    exact ⟨hAll,hAccept.trans ((hB out).2.trans ((hA input).2.2 rep hRep))⟩

end P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput

namespace P13.Diagnostics.ReachabilityDFA
open P13.Diagnostics.Indexed.PhysicalAdapter

/-- The full current Proposition 9.2 on the standard binary model.
Neither DFA-emptiness hardness, composition nor a recognizer
preimage is an extra theorem argument. -/
theorem proposition_9_2 : FixedLogspaceComplete RawPositiveTyping :=
  proposition_9_2_of_virtual_input VirtualInput.logspace_recognizer_preimage
    VirtualInput.deterministic_logspace_compose

end P13.Diagnostics.ReachabilityDFA
