import P13.PackedArcRead
import P13.PhysicalTableRead.TwoTrackWideLookup

/-! The source-input observation works directly from an
interleaved register bank, so no separate contiguous scratch
tape or random input oracle is needed. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

theorem lookupResult_exact {C n : ℕ} (input : Fin n→Bool) (goal : Fin (n+2)) (b : ℕ)
    (u : ℕ→Symbol) : lookupResult (C:=C) input goal.val b u =
      mapConfig rightPC (mapConfig rightPC (mapConfig rightPC
        (observed (C:=C) (readInput input goal) goal b u))) := by
  unfold lookupResult result
  have h : (0 : Fin (n+2)).val+goal.val<n+2 := by rw [Fin.val_zero,Nat.zero_add]; exact goal.isLt
  rw [dif_pos h]
  have he : (⟨(0 : Fin (n+2)).val+goal.val,h⟩ : Fin (n+2))=goal := Fin.ext (Nat.zero_add _)
  rw [he]

theorem compiled_bank_source_read {C q c n k : ℕ}
    (zero addr scratch : Fin C) (hzs : zero≠scratch)
    (M : Program q c) (x : Fin n→Bool) (p z : Fin (P11.Complexity.WorkTape.size q n k))
    (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0)
    (ha : value (column addr ws)=(inputAddress (packedCodec q n k p)).val)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let goal := inputAddress (packedCodec q n k p)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (ws' : List (Row C)) (obs : InputSymbol),
      as.length≤4*(4*(C*ws.length)+i.val+7+(goal.val+1)*(4*(C*ws.length)+3)) ∧
      Within (compile (lookup zero addr scratch)) x (2*(b+1+C*ws.length)+1)
        (encode (lookupStart addr i (b+1) t)) as ∧
      read (unboundedStep (compile (lookup zero addr scratch)) x)
        (encode (lookupStart addr i (b+1) t)) as =
        encode (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC (observed (C:=C) obs goal b u)))) ∧
      localArc M obs p z=packedArcBit M x p z ∧
      Rows u (b+1) ws' ∧ ws'.length=ws.length ∧
      (∀ p,p≠scratch → column p ws'=column p ws) ∧
      (∀ p,p≤b ∨ b+C*ws.length<p → u p=t p) := by
  let goal := inputAddress (packedCodec q n k p)
  obtain ⟨as,u,ws',hL,hS,hR,hW,hLen,hFrame,hRest⟩ :=
    compiled_lookup zero addr scratch hzs x i b t ws hz hl hw hr
  rw [ha] at hL hR
  rw [lookupResult_exact] at hR
  exact ⟨as,u,ws',readInput x goal,hL,hS,hR,localArc_exact M x p z,hW,hLen,hFrame,hRest⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
