import P13.PackedOrdinalArithmetic
import P13.PackedArcRead

/-! The verified arithmetic and tape operations implement precisely
the observation-dependent ordinal transition. This describes the
boundary between the finite program action and the register code;
it is not yet one continuously linked binary-tape program. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

open P11.Complexity.WorkTape

def acceptingRank (q n k : ℕ) : Fin (size q n k) := ⟨0,by unfold size; omega⟩
def rejectingRank (q n k : ℕ) : Fin (size q n k) := ⟨1,by unfold size; omega⟩

theorem acceptingRank_decode (q n k : ℕ) : packedCodec q n k (acceptingRank q n k)=none := by
  apply (decode q n k).injective
  have H (a : Fin (size q n k)) : decode q n k (packedCodec q n k a)=codec q n k a := by
    simp [packedCodec]
  rw [H]
  rfl

theorem rejectingRank_decode (q n k : ℕ) : packedCodec q n k (rejectingRank q n k)=some none := by
  apply (decode q n k).injective
  have H (a : Fin (size q n k)) : decode q n k (packedCodec q n k a)=codec q n k a := by
    simp [packedCodec]
  rw [H]
  rfl

theorem rank_reencode_accepting (q n k : ℕ) : (packedCodec q n k).symm none=acceptingRank q n k := by
  apply (packedCodec q n k).injective
  rw [Equiv.apply_symm_apply,acceptingRank_decode]

theorem rank_reencode_rejecting (q n k : ℕ) : (packedCodec q n k).symm (some none)=rejectingRank q n k := by
  apply (packedCodec q n k).injective
  rw [Equiv.apply_symm_apply,rejectingRank_decode]

def rankTick {q c n k : ℕ} (M : Program q c) (u : InputSymbol) (p : Fin (size q n k))
    (a : Fin c) : Fin (size q n k) :=
  (packedCodec q n k).symm (localStep M u (packedCodec q n k p) a)

theorem rankTick_exact {q c n k : ℕ} (M : Program q c) (input : Fin n→Bool)
    (p : Fin (size q n k)) (a : Fin c) :
    rankTick M (readInput input (inputAddress (packedCodec q n k p))) p a =
      packedOrdinalStep M input p a := by rw [rankTick,localStep_exact,packedOrdinalStep]

theorem rankTick_accept {q c n k : ℕ} (M : Program q c) (u : InputSymbol)
    (s : Fin q) (i : Fin (n+2)) (j : Fin (k+1)) (w : Fin (2^(k+1))) (a : Fin c)
    (h : M.action s u (w.val.testBit j.val) a=.accept) :
    rankTick M u (activeRank s i j w) a=acceptingRank q n k := by
  rw [rankTick,activeRank_decode]
  simp [localStep,h,rank_reencode_accepting]

theorem rankTick_reject {q c n k : ℕ} (M : Program q c) (u : InputSymbol)
    (s : Fin q) (i : Fin (n+2)) (j : Fin (k+1)) (w : Fin (2^(k+1))) (a : Fin c)
    (h : M.action s u (w.val.testBit j.val) a=.reject) :
    rankTick M u (activeRank s i j w) a=rejectingRank q n k := by
  rw [rankTick,activeRank_decode]
  simp [localStep,h,rank_reencode_rejecting]

theorem rankTick_next {q c n k : ℕ} (M : Program q c) (u : InputSymbol)
    (s s' : Fin q) (i i' : Fin (n+2)) (j j' : Fin (k+1)) (w : Fin (2^(k+1))) (a : Fin c)
    (v : Bool) (di dj : Direction)
    (h : M.action s u (w.val.testBit j.val) a=.next s' v di dj)
    (hI : move di i=some i') (hJ : move dj j=some j') :
    rankTick M u (activeRank s i j w) a=activeRank s' i' j' (packedWrite w j v) := by
  rw [rankTick,activeRank_decode]
  simp [localStep,h,hI,hJ,activeRank_encode]

theorem rankTick_overrun {q c n k : ℕ} (M : Program q c) (u : InputSymbol)
    (s s' : Fin q) (i : Fin (n+2)) (j : Fin (k+1)) (w : Fin (2^(k+1))) (a : Fin c)
    (v : Bool) (di dj : Direction)
    (h : M.action s u (w.val.testBit j.val) a=.next s' v di dj)
    (hBad : move di i=none ∨ move dj j=none) :
    rankTick M u (activeRank s i j w) a=rejectingRank q n k := by
  rw [rankTick,activeRank_decode]
  rcases hBad with hI|hJ
  · simp [localStep,h,hI,rank_reencode_rejecting]
  · cases hI : move di i <;> simp [localStep,h,hI,hJ,rank_reencode_rejecting]

end P13.Diagnostics.Indexed.PhysicalAdapter
