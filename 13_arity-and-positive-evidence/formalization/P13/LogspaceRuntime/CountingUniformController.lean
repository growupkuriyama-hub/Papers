import P13.LogspaceRuntime.CountingPackedController
import P13.LogspaceRuntime.WorkTapeStandardConnection

/-! Uniform storage and exact control-level complement for a fixed
unbounded binary-work-tape program with a logarithmic accepting-space
bound. The controller still uses indexed arithmetic and one read-only
edge evaluator, not compiled head motions. -/
namespace P11.Complexity.WorkTape

open P11.FixedTyping.LabelledGraph
open Stream.Machine

theorem standard_nonacceptance_iff_layout_run {q c n : ℕ} (M : Program q c)
    (cap : ℕ → ℕ) (space : AcceptingSpace M cap) (input : Fin n → Bool) :
    let k := cap n
    let v := size q n k
    let s := first q c n k M
    let z := last q n k
    IndexedMachine.Run (layoutCode (packedOrdinalStep M input) (ordinalVertex s) s z
      (v-1) v (packedArcBit M input) (Nat.sub_le v 1))
      (packControl v (Stream.Machine.start v (v-1) (Nat.zero_lt_of_lt s.isLt) (Nat.sub_le v 1))) () ↔
    ¬ Reach (unboundedStep M input) (unboundedStart M) none :=
  (not_accepts_iff_layout_run M input).trans
    (not_congr (accepts_iff_unbounded_of_bound M input (cap n) (space input)))

theorem uniform_counting_controller_bits (q c n scale slack : ℕ) :
    let v := size q n (logarithmicCut scale slack n)
    Fintype.card (Layout v (Fin v) × Choice (Fin c)) ≤
      2^((13*(2*scale+1))*inputBits n+(14*(q+c+1)+26*(slack+1)+45)) := by
  let h := q+c+1
  let k := logarithmicCut scale slack n
  let b := h+inputBits n+2*(scale*inputBits n+(slack+1))+2
  dsimp only
  change Fintype.card (Layout (size q n k) (Fin (size q n k)) × Choice (Fin c)) ≤ _
  have hq : q≤2^h := (show q≤h by dsimp [h]; omega).trans Nat.lt_two_pow_self.le
  have hc : c≤2^h := (show c≤h by dsimp [h]; omega).trans Nat.lt_two_pow_self.le
  have hv : size q n k≤2^b := size_bit_bound q n k (inputBits n) scale (slack+1) h
    hq (inputBits_covers n) (by simp [k,logarithmicCut,Nat.add_assoc])
  have hchoice : Fintype.card (Choice (Fin c))≤2^(h+2) := by
    simp only [Choice,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,pow_add]
    have := Nat.one_le_pow h 2 (by decide)
    norm_num
    omega
  rw [Fintype.card_prod]
  calc
    _ ≤ 2^(13*b+17)*2^(h+2) := Nat.mul_le_mul (controller_bits _ b hv) hchoice
    _ = _ := by
      rw [←pow_add]
      congr 1
      simp only [b,h]
      ring

end P11.Complexity.WorkTape
