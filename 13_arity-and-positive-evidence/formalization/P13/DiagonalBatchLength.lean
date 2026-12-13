import P13.DiagonalBatchCode
import P13.ShortestPowerSlot

/-! Count the literal spelling, not just a distributionally
equivalent word. All m protected replacements make a genuine
strict shortening of the batch at their original positions. -/
namespace P13.OneHole
open P11.FixedTyping

variable {A : Type*}

theorem collected_batch_length (a w : Word A) (p : ℕ) (ds : List ℕ) :
    (collectedBatch a w p ds).length=
      (p+(ds.map (·-p)).sum)*a.length+(ds.length+1)*w.length := by
  induction ds using List.reverseRecOn with
  | nil =>
    simp only [collectedBatch,List.foldl_nil,List.map_nil,List.sum_nil,List.length_nil,
      Nat.add_zero,Nat.zero_add,Nat.one_mul,FreeMonoid.length_mul,word_length_pow]
  | append_singleton ds d ih =>
    have hh : collectedBatch a w p (ds++[d])=collectedBatch a w p ds*a^(d-p)*w := by
      simp only [collectedBatch,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [hh,FreeMonoid.length_mul,FreeMonoid.length_mul,ih,word_length_pow]
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
      List.sum_nil,Nat.add_zero,List.length_append,List.length_singleton,Nat.add_mul]
    omega

theorem collected_batch_strict (a z : Word A) {p w : ℕ} (hw : w≤p)
    (hz : z.length<w*a.length) (ds : List ℕ) :
    (collectedBatch a (z*a^(p-w)) p ds).length<
      (p+(ds.map (·-p)).sum+(ds.length+1)*p)*a.length := by
  have hPad : (z*a^(p-w)).length<p*a.length := by
    rw [FreeMonoid.length_mul,word_length_pow]
    rw [show p*a.length=w*a.length+(p-w)*a.length by rw [←Nat.add_mul,Nat.add_sub_of_le hw]]
    exact Nat.add_lt_add_right hz _
  rw [collected_batch_length,Nat.add_mul (p+(ds.map (·-p)).sum),Nat.mul_assoc (ds.length+1)]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hPad (Nat.succ_pos _)) _

end P13.OneHole
