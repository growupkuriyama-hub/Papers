import P13.DiagonalBatchReplay

/-! Each completed batch has a semantic change to A^u Z,
backed by the literal multi-graft on that original interval.
The protected prefix and virtual site exactly fill the old span. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG

variable {A N : Type*} {G : BinaryCFG N A} {X Y : N} {p : Parse G X}

theorem batch_distances_append (q : ℕ→ℕ) (i n : ℕ) :
    batchDistances q i (n+1)=batchDistances q i n++[q (i+(n+1))-q (i+n)] := by
  unfold batchDistances
  rw [←List.range'_append_1,List.map_append]
  simp only [List.range'_one,List.map_cons,List.map_nil,Nat.add_assoc]

theorem batch_length_identity (q : ℕ→ℕ) (i d n : ℕ)
    (hGap : ∀ j<n, q (i+j)+d≤q (i+(j+1))) :
    q i+n*d+((batchDistances q i n).map (·-d)).sum=q (i+n) := by
  induction n with
  | zero => simp [batchDistances]
  | succ n ih =>
    have hPrev := ih (fun j hj => hGap j (hj.trans (Nat.lt_succ_self _)))
    have hLast := hGap n (Nat.lt_succ_self _)
    rw [batch_distances_append,List.map_append,List.sum_append,Nat.succ_mul]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega

structure BatchCode (p : Parse G X) (a : PosWord A) (pre : List A) (begin finish : ℕ)
    (d m : ℕ) (zw : Word A) where
  front : ℕ
  code : DistChange p (pre.length+begin*a.val.length) (pre.length+finish*a.val.length)
  shape : code.word=a.val^front*zw
  span : finish-begin=front+m*d

theorem batch_code (a : PosWord A) (z : Word A)
    {pre post : List A} {R : ℕ}
    (hWord : p.yield=pre++LocalPeriod.powerWord a.val.toList R++post)
    (g : ℕ→GuardedFrame p Y a.val.toList R pre.length) (q : ℕ→ℕ) (alt : Parse G Y)
    {w d i n : ℕ} (hw : w≤d) (hi : d≤q i)
    (hFrames : ∀ j≤n, (g (i+j)).lo=pre.length+q (i+j)*a.val.length ∧
      (g (i+j)).hi=pre.length+(q (i+j)+w)*a.val.length ∧
      paddedReplacement (g (i+j)).frame alt=z.toList ∧ q (i+j)+d≤R)
    (hGap : ∀ j<n, q (i+j)+d≤q (i+(j+1)))
    (hComm : ∀ k, k=d ∨ k∈batchDistances q i n →
      WordDist G.lang ((z*a.val^(d-w))*a.val^k) (a.val^k*(z*a.val^(d-w)))) :
    Nonempty (BatchCode p a pre (q i-d) (q (i+n)+d) d (n+1) ((z*a.val^(d-w))^(n+1))) := by
  let ds := batchDistances q i n
  let z' := z*a.val^(d-w)
  let front := d+(ds.map (·-d)).sum
  let final := z'^(n+1)
  have hLen : ds.length=n := by simp only [ds,batchDistances,List.length_map,List.length_range']
  obtain ⟨c,hc⟩ := literal_batch_replay a z hWord g q alt hw hi hFrames hGap
  have hD (k : ℕ) (hk : k∈ds) : d≤k ∧ WordDist G.lang (z'*a.val^k) (a.val^k*z') := by
    refine ⟨?_,hComm k (Or.inr hk)⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
    obtain ⟨k,hk,he⟩ := List.mem_range'.mp hj
    simp only [Nat.one_mul] at he
    rw [he]
    exact Nat.le_sub_of_add_le (by simpa only [Nat.add_assoc,Nat.add_comm] using hGap k hk)
  have hRep := collect_batch a.val z' d ds (hComm d (Or.inl rfl)) hD
  rw [hLen,←hc] at hRep
  let e : DistChange p (pre.length+(q i-d)*a.val.length) (pre.length+(q (i+n)+d)*a.val.length) :=
    ⟨c,a.val^front*final,hRep⟩
  have hSpan := batch_length_identity q i d n hGap
  change q i+n*d+(ds.map (·-d)).sum=q (i+n) at hSpan
  refine ⟨⟨front,e,rfl,?_⟩⟩
  rw [Nat.succ_mul]
  dsimp only [front]
  omega

end P13.OneHole
