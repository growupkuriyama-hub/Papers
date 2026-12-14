import P13.PhysicalCounting.VirtualWriterReplay

/-! The finite replay is an implementation of the ordinary
unbounded binary writer. Truncation preserves the emission before
each step; this matters for a bit emitted on the accepting step. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput

def packCut {q N : ℕ} (k : ℕ) (p : UnboundedState q N) : Packed q N k :=
  (decode q N k).symm (truncate k p)

theorem pack_cut_step {q N k : ℕ} (V : BinaryWriter q 1) (x : Fin N→Bool)
    (p : UnboundedState q N) (a : Fin 1) (hp : inside k p) :
    packCut k (unboundedStep V.machine x p a)=packedStep V.machine x (packCut k p) a := by
  apply (decode q N k).injective
  simp only [packCut,decode_step,Equiv.apply_symm_apply]
  exact truncate_step V.machine x k p a hp

private theorem pack_cut_output {q N k : ℕ} (V : BinaryWriter q 1) (x : Fin N→Bool)
    (p : UnboundedState q N) (a : Fin 1) (hp : inside k p) :
    tickOutput V x (packCut k p)=V.outputAt x p a := by
  have ha : a=0 := Subsingleton.elim _ _
  subst a
  rcases p with _|(_|⟨s,I,J,t⟩)
  · rfl
  · rfl
  have hj : J<k+1 := hp
  let j : Fin (k+1) := ⟨J,hj⟩
  let w := (tapeCodec (k+1)).symm (fun b => t b.val)
  have he : packCut k (some (some (s,I,J,t)))=some (some (s,I,j,w)) := by
    apply (decode q N k).injective
    simp only [packCut,Equiv.apply_symm_apply,truncate,dif_pos hj]
    change some (some (s,I,j,fun p => t p.val))=some (some (s,I,j,tapeCodec (k+1) w))
    rw [show tapeCodec (k+1) w=(fun p => t p.val) from (tapeCodec (k+1)).apply_symm_apply _]
  have hbit : w.val.testBit j.val=t J := by
    rw [← tapeCodec_bit]
    exact congrFun ((tapeCodec (k+1)).apply_symm_apply _) j
  rw [he]
  simp [tickOutput,BinaryWriter.outputAt,hbit]

theorem pack_cut_trace {q N k : ℕ} (V : BinaryWriter q 1) (x : Fin N→Bool)
    {p : UnboundedState q N} {as : List (Fin 1)} (h : Within V.machine x k p as) :
    read (packedStep V.machine x) (packCut k p) as=packCut k (read (unboundedStep V.machine x) p as) ∧
    emission (packedStep V.machine x) (fun p _ => tickOutput V x p) (packCut k p) as=
      emission (unboundedStep V.machine x) (V.outputAt x) p as := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @cons p a as hp ht ih =>
    have he := pack_cut_step V x p a hp
    refine ⟨by rw [read_cons,read_cons,←he,ih.1],?_⟩
    simp only [emission,←he,ih.2,pack_cut_output V x p a hp]

theorem pack_cut_start {q N : ℕ} (V : BinaryWriter q 1) (k : ℕ) :
    packCut k (unboundedStart (n:=N) V.machine)=some (some (V.machine.initial,0,0,0)) := by
  have hj : (0:ℕ)<k+1 := by omega
  apply (decode q N k).injective
  simp only [packCut,Equiv.apply_symm_apply,unboundedStart,truncate,dif_pos hj]
  change some (some (V.machine.initial,0,(0 : Fin (k+1)),fun _=>false))=
    some (some (V.machine.initial,0,0,tapeCodec (k+1) (0 : Fin (2^(k+1)))))
  have he : tapeCodec (k+1) (0 : Fin (2^(k+1)))=(fun _=>false) := by
    funext j
    rw [tapeCodec_bit]
    change ((0:ℕ)%(2^(k+1))).testBit j.val=false
    simp
  rw [he]

set_option maxHeartbeats 1650000 in
theorem total_writer_prepared_replay {q N b W slope shift : ℕ}
    (V : BinaryWriter q 1) (x : Fin N→Bool)
    (t : ℕ→Symbol) (ws : List (Row 128)) (target : ℕ)
    (hReady : Ready b W t ws)
    (hB : LiveBank (ni:=N+2) (k:=slope*inputBits N+shift+1) false ws V.machine.initial 0 0 0)
    (hSt : bankNumbers ws (simStatus false)=0)
    (hCursor : replayCursor.Reads (bankNumbers ws) target .empty)
    (hFit : slope*inputBits N+shift+1≤W)
    (hCapacity : replayWidth q slope shift N≤W)
    (hSize : max q 3≤2^W)
    (hSpace : ∀ as, Within V.machine x (slope*inputBits N+shift) (unboundedStart V.machine) as)
    (hTotal : ∃ as, read (unboundedStep V.machine x) (unboundedStart V.machine) as=none) :
    ∃ output cur,
      (∀ as, read (unboundedStep V.machine x) (unboundedStart V.machine) as=none →
        emission (unboundedStep V.machine x) (V.outputAt x) (unboundedStart V.machine) as=output) ∧
      cur.matches target output ∧
      RunBank (writerReplay V) x 0 b W t (fun result => bankNumbers result (simStatus false)=1 ∧
        replayCursor.Reads (bankNumbers result) target cur ∧ TickFrame ws result) := by
  let k := slope*inputBits N+shift
  obtain ⟨as,output,hExit,hO,hLen,_,hUnique⟩ := deterministic_total_output V x hSpace hTotal
  obtain ⟨hP,hE⟩ := pack_cut_trace V x (hSpace as)
  rw [hExit,pack_cut_start] at hP
  rw [hO,pack_cut_start] at hE
  let p : Packed q N k := some (some (V.machine.initial,0,0,0))
  let cur := replayModel V x target p .empty as
  have hC := fold_cursor_exact (packedStep V.machine x) (fun p _ => tickOutput V x p) target p as
  change cur.matches target (emission (packedStep V.machine x) (fun p _ => tickOutput V x p) p as) at hC
  rw [hE] at hC
  have hLen' : Cursor.empty.count+as.length<2^W := by
    have h1 := hLen.trans_lt (size_lt_replayCapacity q slope shift N)
    have h2 := Nat.pow_le_pow_right (by decide : 0<2) hCapacity
    change 0+as.length<_
    omega
  obtain ⟨u,out,steps,hA,hSpace',hR,hPost⟩ :=
    writer_replay_first V x as V.machine.initial (0 : Fin (N+2)) (0 : Fin (k+1)) 0 t ws target .empty
      hReady hB hSt hCursor hFit hSize hLen' hP
  exact ⟨output,cur,hUnique,hC,u,out,steps.length,⟨⟨writerStatusPC V 1,steps,le_rfl,hSpace',hA⟩⟩,
    hR,hPost.1,hPost.2⟩

end P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
