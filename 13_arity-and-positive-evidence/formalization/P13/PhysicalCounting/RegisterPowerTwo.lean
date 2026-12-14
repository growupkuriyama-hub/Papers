import P13.PhysicalEmbeddedArithmetic
import P13.PhysicalSerial

/-! An aligned call for the existing physical mask controller. The
index column is scratch (the last subtract wraps); the zero input and
all unrelated columns are protected. The numerical exponent is not a
parameter of the finite controller. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

def powerTwo {C : ℕ} (L : Fin 3↪Fin C) : AlignedRoutine :=
  ⟨3*Wide.size C,drive (liftDriver L maskDriver),nodeExit maskDone⟩

theorem power_two_first {C N : ℕ} (L : Fin 3↪Fin C) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (e : ℕ)
    (hZero : value (column (L 0) ws)=0) (hE : value (column (L 1) ws)=e)
    (hOne : value (column (L 2) ws)=1) (hFit : e<ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+C*ws.length)=marker) :
    ∃ u out, AlignedRun (powerTwo L) x i (b+1) (b+1+C*ws.length)
      ((2*e+1)*(4*(C*ws.length)+3)) t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+C*ws.length)=marker ∧
      value (column (L 2) out)=2^e ∧ column (L 0) out=column (L 0) ws ∧
      ∀ p,p∉Set.range L → column p out=column p ws := by
  obtain ⟨out,hRun,hVal,hKeepZ,hKeep⟩ := mask_until_embedded L x i ws e hZero hE hOne hFit
  obtain ⟨as,u,hLen,hB,hEx,hU,hFrame⟩ := hRun.replay b t hL hRows hR
  rw [List.length_replicate] at hLen
  change (∀ p,p≤b ∨ b+C*ws.length<p → u p=t p) at hFrame
  let D := liftDriver L maskDriver
  let pc := drivePC (2 : Fin 3) ((D.cmd 2).macro (c:=1)).initial
  have hIn : driveStart D 0 i (b+1) t=alignedAt (powerTwo L).code.initial i (b+1) t := rfl
  have hOut : driveStart D 2 i (b+1) u=alignedAt pc i (b+1) u := rfl
  refine ⟨u,out,⟨⟨pc,as,hLen,?_,?_⟩⟩,hU,hRun.live.width,?_,?_,hVal,hKeepZ,hKeep⟩
  · rwa [←hIn]
  · rwa [←hIn,←hOut]
  · exact (hFrame _ (.inl le_rfl)).trans hL
  · exact (hFrame _ (.inr (by omega))).trans hR

end P13.Diagnostics.Indexed.PhysicalAdapter
