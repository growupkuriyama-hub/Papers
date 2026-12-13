import P13.DiagonalBatchTypes
import P13.DiagonalBatchLayout

/-! Build one complete literal batch change, with the exact
original endpoints and exact successive distances. No semantic
replacement is used until after this actual replay. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N : Type*} {G : BinaryCFG N A} {X Y : N} {p : Parse G X}

def batchDistances (q : ℕ→ℕ) (i k : ℕ) : List ℕ :=
  (List.range' i k).map (fun j => q (j+1)-q j)

theorem literal_batch_replay (a : PosWord A) (z : Word A)
    {pre post : List A} {R : ℕ} (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (g : ℕ→GuardedFrame p Y a.val.toList R pre.length) (q : ℕ→ℕ) (alt : Parse G Y)
    {w d i n : ℕ} (hw : w≤d) (hi : d≤q i)
    (hFrames : ∀ j≤n, (g (i+j)).lo=pre.length+q (i+j)*a.val.length ∧
      (g (i+j)).hi=pre.length+(q (i+j)+w)*a.val.length ∧
      paddedReplacement (g (i+j)).frame alt=z.toList ∧ q (i+j)+d≤R)
    (hGap : ∀ j<n, q (i+j)+d≤q (i+(j+1))) :
    ∃ c : ParseChange p (pre.length+(q i-d)*a.val.length)
      (pre.length+(q (i+n)+d)*a.val.length),
      FreeMonoid.ofList c.factor=collectedBatch a.val (z*a.val^(d-w)) d (batchDistances q i n) := by
  induction n with
  | zero =>
    obtain ⟨hL,hR,hZ,hFit⟩ := hFrames 0 le_rfl
    obtain ⟨site,hS⟩ := guard_end_with_old_copies a z hWord (g (i+0)) alt hZ hw hFit hL hR
    let start := pre.length+(q i-d)*a.val.length
    have hE : (q i-d)+d=q (i+0) := by rw [Nat.add_zero,Nat.sub_add_cancel hi]
    have hStart : start≤(g (i+0)).lo := by
      rw [hL]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
    have hTail : (g (i+0)).lo≤pre.length+(q (i+0)+d)*a.val.length := by
      rw [hL]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
    let preChange := ParseChange.unchanged p start (g (i+0)).lo
    have hPre : preChange.factor=powerWord a.val.toList d := by
      have h := unchanged_aligned_power p pre a.val.toList post R (q i-d) d hWord (by rw [hE]; omega)
      rw [hE] at h
      change (ParseChange.unchanged p start (g (i+0)).lo).factor=_
      rw [hL]
      exact h
    refine ⟨preChange.append site hStart hTail,?_⟩
    simp only [ParseChange.factor_append,FreeMonoid.ofList_append,hPre,powerWord_ofList,
      FreeMonoid.ofList_toList,hS,collectedBatch,batchDistances,List.range'_zero,List.map_nil,List.foldl_nil]
  | succ n ih =>
    obtain ⟨hL,hR,hZ,hFit⟩ := hFrames (n+1) le_rfl
    obtain ⟨curr,hCurr⟩ := ih (fun j hj => hFrames j (hj.trans (Nat.le_succ _)))
      (fun j hj => hGap j (hj.trans (Nat.lt_succ_self _)))
    have hStep := hGap n (Nat.lt_succ_self _)
    have hStart : pre.length+(q i-d)*a.val.length≤pre.length+(q (i+n)+d)*a.val.length := by
      have hAccum := accumulated_spacing (fun j => q (i+j)) (N:=n+1) (gap:=d) (i:=0)
        (fun j hj => hGap j (by omega)) n (by omega)
      simp only [Nat.add_zero,Nat.zero_add] at hAccum
      have h0 : q i≤q (i+n) := (Nat.le_add_right _ _).trans hAccum
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans
        (h0.trans (Nat.le_add_right _ _)))) _
    obtain ⟨c,hC⟩ := extend_between_guards a z hWord (g (i+(n+1))) alt hZ hw hStep hFit hL hR hStart curr
    refine ⟨c,?_⟩
    rw [hC,hCurr]
    have hList : batchDistances q i (n+1)=batchDistances q i n++[q (i+(n+1))-q (i+n)] := by
      unfold batchDistances
      rw [←List.range'_append_1,List.map_append]
      simp only [List.range'_one,List.map_cons,List.map_nil,Nat.add_assoc]
    rw [hList]
    simp only [collectedBatch,List.foldl_append,List.foldl_cons,List.foldl_nil]

end P13.OneHole
