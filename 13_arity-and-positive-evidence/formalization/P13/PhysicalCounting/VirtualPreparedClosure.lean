import P13.PhysicalCounting.VirtualComposedProtocol
import P13.PhysicalCounting.VirtualCompilerCapacity

/-! The prepared composed machine recognizes precisely the original
downstream language on the virtual output. Successful downstream
traces can be reproduced with the same write-only output. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput TwoTrack.CommandLoop

def composedEntry {p q c N : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c)
    (b : ℕ) (t : ℕ→Symbol) : Config ((2+c)*composedWidth A B) N :=
  mapConfig (pc choosePhase) (readyAt A B choosePhase b t)

theorem composed_entry_at {p q c N : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c)
    (b : ℕ) (t : ℕ→Symbol) :
    composedEntry A B b t=alignedAt (composedSource A B).machine.initial (0 : Fin (N+2)) (b+1) t := rfl

def SourceContract {q c N : ℕ} (W : SourceWriter q c) (x : Fin N→Bool) (cap : ℕ)
    (entry : Config q N) (targets : List Bool→Prop) : Prop :=
  (∀ as, BoundedTrace W.machine x cap entry as) ∧
  ((∃ as, read (TwoTrack.step W.machine x) entry as=none) → ∃ out,targets out) ∧
  (∀ out,targets out → ∃ as, read (TwoTrack.step W.machine x) entry as=none ∧
    emission (TwoTrack.step W.machine x) (W.outputAt x) entry as=out)

set_option maxHeartbeats 1700000 in
theorem prepared_composition {p q c N b W slope shift k : ℕ}
    (A : BinaryWriter p 1) (B : BinaryWriter q c) (default : Fin c) (x : Fin N→Bool)
    (out : List Bool) (s : Live q out.length k) (t : ℕ→Symbol) (ws : List (Row 128))
    (hR : Ready b W t ws) (hMeta : FeederFields N (slope*inputBits N+shift) ws)
    (hState : StateBank true ws (some (some s) : Packed q out.length k))
    (hFitA : slope*inputBits N+shift+1≤W) (hFitB : k+1≤W)
    (hCapacity : replayWidth p slope shift N≤W) (hSizeA : max p 4≤2^W) (hSizeB : max q 3≤2^W)
    (hSpace : ∀ as, Within A.machine x (slope*inputBits N+shift) (unboundedStart A.machine) as)
    (report : List (Fin 1))
    (hTotal : read (unboundedStep A.machine x) (unboundedStart A.machine) report=none)
    (hOutput : emission (unboundedStep A.machine x) (A.outputAt x) (unboundedStart A.machine) report=out) :
    SourceContract (composedSource A B) x (b+1+128*W) (composedEntry A B b t)
      (PackedWrites B (listInput out) (some (some s))) := by
  have hp : ScheduleBank A B b W (slope*inputBits N+shift) choosePhase (readyAt A B choosePhase b t)
      (.choose s : Schedule c q out.length k) := ⟨t,ws,rfl,rfl,hR,hMeta,hState⟩
  have hProto := composed_protocol (b:=b) A B default x out hFitA hFitB hCapacity hSizeA hSizeB
    hSpace report hTotal hOutput
  have hAll := hProto.space hp
  refine ⟨hAll,?_,?_⟩
  · rintro ⟨as,hAccept⟩
    change read (TwoTrack.step (program (composedDriver A B)) x)
      (mapConfig (pc choosePhase) (readyAt A B choosePhase b t)) as=none at hAccept
    have hPhysical := (compiled_driver_iff (composedDriver A B) x choosePhase
      (k:=b+1+128*W) (readyAt A B choosePhase b t)).mp
      ⟨TwoTrack.expand as,(hAll as).expand,by rw [read_expand,hAccept]; rfl⟩
    obtain ⟨word,hWord⟩ := hProto.sound hPhysical (.choose s) hp
    exact ⟨word,schedule_run_sound B (listInput out) hWord⟩
  · intro word hWord
    obtain ⟨as,_,hA,hO⟩ := hProto.replay (packed_writes_choose B (listInput out) s word hWord)
      choosePhase (readyAt A B choosePhase b t) hp
    exact ⟨as,hA,hO⟩

private theorem down_cut_step {q c n k : ℕ} (B : BinaryWriter q c) (y : Fin n→Bool)
    (p : UnboundedState q n) (a : Fin c) (hp : inside k p) :
    packCut k (unboundedStep B.machine y p a)=packedStep B.machine y (packCut k p) a := by
  apply (decode q n k).injective
  simp only [packCut,decode_step,Equiv.apply_symm_apply]
  exact truncate_step B.machine y k p a hp

private theorem down_cut_output {q c n k : ℕ} (B : BinaryWriter q c) (y : Fin n→Bool)
    (p : UnboundedState q n) (a : Fin c) (hp : inside k p) :
    downEmission B y (packCut k p) a=B.outputAt y p a := by
  rcases p with _|(_|⟨s,I,J,t⟩)
  · rfl
  · rfl
  have hj : J<k+1 := hp
  let j : Fin (k+1) := ⟨J,hj⟩
  let w := (tapeCodec (k+1)).symm (fun b => t b.val)
  have he : packCut k (some (some (s,I,J,t)))=some (some (s,I,j,w)) := by
    apply (decode q n k).injective
    simp only [packCut,Equiv.apply_symm_apply,truncate,dif_pos hj]
    change some (some (s,I,j,fun p => t p.val))=some (some (s,I,j,tapeCodec (k+1) w))
    rw [show tapeCodec (k+1) w=(fun p => t p.val) from (tapeCodec (k+1)).apply_symm_apply _]
  have hbit : w.val.testBit j.val=t J := by
    rw [← tapeCodec_bit]
    exact congrFun ((tapeCodec (k+1)).apply_symm_apply _) j
  rw [he]
  simp [downEmission,BinaryWriter.outputAt,hbit]

theorem downstream_trace_exact {q c n k : ℕ} (B : BinaryWriter q c) (y : Fin n→Bool)
    {p : UnboundedState q n} {as : List (Fin c)} (h : Within B.machine y k p as) :
    read (packedStep B.machine y) (packCut k p) as=packCut k (read (unboundedStep B.machine y) p as) ∧
    emission (packedStep B.machine y) (downEmission B y) (packCut k p) as=
      emission (unboundedStep B.machine y) (B.outputAt y) p as := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @cons p a as hp ht ih =>
    have he := down_cut_step B y p a hp
    refine ⟨by rw [read_cons,read_cons,←he,ih.1],?_⟩
    simp only [emission,←he,ih.2,down_cut_output B y p a hp]

theorem downstream_pack_start {q c n : ℕ} (B : BinaryWriter q c) (k : ℕ) :
    packCut k (unboundedStart (n:=n) B.machine)=some (some (B.machine.initial,0,0,0)) := by
  have hj : (0:ℕ)<k+1 := by omega
  apply (decode q n k).injective
  simp only [packCut,Equiv.apply_symm_apply,unboundedStart,truncate,dif_pos hj]
  change some (some (B.machine.initial,0,(0 : Fin (k+1)),fun _=>false))=
    some (some (B.machine.initial,0,0,tapeCodec (k+1) (0 : Fin (2^(k+1)))))
  have he : tapeCodec (k+1) (0 : Fin (2^(k+1)))=(fun _=>false) := by
    funext j
    rw [tapeCodec_bit]
    change ((0:ℕ)%(2^(k+1))).testBit j.val=false
    simp
  rw [he]

private theorem pack_cut_accept {q n k : ℕ} (p : UnboundedState q n) :
    packCut k p=none ↔ p=none := by
  rcases p with _|(_|⟨s,I,J,t⟩)
  · simp [packCut,truncate,accept,decode]
  · simp [packCut,truncate,reject,decode]
  · by_cases h : J<k+1 <;> simp [packCut,truncate,h,reject,decode]

/-- The virtual input bound may be larger than the downstream
machine's stipulated bound: all its traces already stay within it. -/
theorem packed_writes_exact {q c n : ℕ} (B : BinaryWriter q c) (y : Fin n→Bool) (k : ℕ)
    (hSpace : ∀ as, Within B.machine y k (unboundedStart B.machine) as) (word : List Bool) :
    PackedWrites B y (some (some (B.machine.initial,0,(0 : Fin (k+1)),0))) word ↔
    ∃ as, read (unboundedStep B.machine y) (unboundedStart B.machine) as=none ∧
      emission (unboundedStep B.machine y) (B.outputAt y) (unboundedStart B.machine) as=word := by
  constructor
  · rintro ⟨as,hA,hO⟩
    obtain ⟨hR,hE⟩ := downstream_trace_exact B y (hSpace as)
    rw [downstream_pack_start] at hR hE
    exact ⟨as,(pack_cut_accept _).mp (hR.symm.trans hA),hE.symm.trans hO⟩
  · rintro ⟨as,hA,hO⟩
    obtain ⟨hR,hE⟩ := downstream_trace_exact B y (hSpace as)
    rw [downstream_pack_start,hA] at hR
    rw [downstream_pack_start] at hE
    exact ⟨as,hR,hE.trans hO⟩

end P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
