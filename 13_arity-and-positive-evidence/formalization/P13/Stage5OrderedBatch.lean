import P13.DiagonalBatchLength
import P13.DiagonalBatchTypes
import P13.DiagonalBatchRank

/-! The ordered product in Appendix C, Step 4. Its factors are
actual grafts in left-to-right order. The gap difference is only
an exponent in the written product, not an observed distance at
which cancellation or commutation may be assumed. -/
namespace P13.OneHole.Stage5
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod
open P13.OneHole

theorem collected_batch_ordered {W : Type*} [Monoid W] (a w : W) (p : ℕ) (ds : List ℕ) :
    collectedBatch a w p ds=a^p*w*(ds.map (fun d => a^(d-p)*w)).prod := by
  have aux (z : W) (ds : List ℕ) :
      ds.foldl (fun u d => u*a^(d-p)*w) z=z*(ds.map (fun d => a^(d-p)*w)).prod := by
    induction ds generalizing z with
    | nil => simp
    | cons d ds ih =>
      rw [List.foldl_cons,ih]
      simp only [List.map_cons,List.prod_cons,mul_assoc]
  exact aux _ _

variable {A N M : Type*} [Monoid M] {G : BinaryCFG N A} {X Y : N} {p : Parse G X}

set_option maxHeartbeats 1200000 in
/-- One actual batch simultaneously exhibits the literal ordered
word, its collected distribution, its monoid type, and the precise
number of letters saved. The zero-gap-list case is one graft. -/
theorem ordered_batch_change (a : PosWord A) (z : Word A)
    {pre post : List A} {R : ℕ} (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (g : ℕ→GuardedFrame p Y a.val.toList R pre.length) (q : ℕ→ℕ) (alt : Parse G Y)
    {w d i n : ℕ} (hw : w≤d) (hi : d≤q i)
    (hFrames : ∀ j≤n, (g (i+j)).lo=pre.length+q (i+j)*a.val.length ∧
      (g (i+j)).hi=pre.length+(q (i+j)+w)*a.val.length ∧
      paddedReplacement (g (i+j)).frame alt=z.toList ∧ q (i+j)+d≤R)
    (hGap : ∀ j<n, q (i+j)+d≤q (i+(j+1)))
    (hShort : z.length<w*a.val.length) (s : Word A →* M)
    (hAbs : s a.val*s (z*a.val^(d-w))=s (z*a.val^(d-w)))
    (hComm : ∀ k, k=d ∨ k∈batchDistances q i n →
      WordDist G.lang ((z*a.val^(d-w))*a.val^k) (a.val^k*(z*a.val^(d-w)))) :
    let ds := batchDistances q i n
    let block := z*a.val^(d-w)
    let u := d+(ds.map (·-d)).sum
    let start := q i-d
    let stop := q (i+n)+d
    ∃ c : ParseChange p (pre.length+start*a.val.length) (pre.length+stop*a.val.length),
      FreeMonoid.ofList c.factor = a.val^d*block*(ds.map (fun j => a.val^(j-d)*block)).prod ∧
      WordDist G.lang (FreeMonoid.ofList c.factor) (a.val^u*block^(n+1)) ∧
      s (FreeMonoid.ofList c.factor)=(s block)^(n+1) ∧
      stop-start=u+(n+1)*d ∧
      c.factor.length+(n+1)*(d*a.val.length-block.length)=(stop-start)*a.val.length ∧
      c.factor.length<(stop-start)*a.val.length := by
  let ds := batchDistances q i n
  let block := z*a.val^(d-w)
  let u := d+(ds.map (·-d)).sum
  let start := q i-d
  let stop := q (i+n)+d
  have len : ds.length=n := by simp [ds,batchDistances]
  obtain ⟨c,hc⟩ := literal_batch_replay a z hWord g q alt hw hi hFrames hGap
  have hD (j : ℕ) (hj : j∈ds) :
      d≤j ∧ WordDist G.lang (block*a.val^j) (a.val^j*block) := by
    refine ⟨?_,hComm _ (.inr hj)⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    obtain ⟨v,hv,he⟩ := List.mem_range'.mp hk
    simp only [Nat.one_mul] at he
    rw [he]
    exact Nat.le_sub_of_add_le (by simpa only [Nat.add_assoc,Nat.add_comm] using hGap v hv)
  have hRep := collect_batch a.val block d ds (hComm d (.inl rfl)) hD
  rw [←hc,len] at hRep
  have hType := collected_batch_type s a.val block d ds hAbs
  rw [←hc,len] at hType
  have hSpan := batch_length_identity q i d n hGap
  change q i+n*d+(ds.map (·-d)).sum=q (i+n) at hSpan
  have hs : stop-start=u+(n+1)*d := by
    unfold stop start u
    rw [Nat.succ_mul]
    omega
  have hShort' : block.length<d*a.val.length := by
    unfold block
    rw [FreeMonoid.length_mul,word_length_pow]
    rw [show d*a.val.length=w*a.val.length+(d-w)*a.val.length by
      rw [←Nat.add_mul,Nat.add_sub_of_le hw]]
    exact Nat.add_lt_add_right hShort _
  have hLen : c.factor.length=u*a.val.length+(n+1)*block.length := by
    change (FreeMonoid.ofList c.factor).length=_
    rw [hc,collected_batch_length,len]
  have hSave : c.factor.length+(n+1)*(d*a.val.length-block.length)=(stop-start)*a.val.length := by
    rw [hLen,Nat.add_assoc,←Nat.mul_add,Nat.add_sub_of_le hShort'.le,hs]
    simp only [Nat.add_mul,Nat.mul_assoc]
  have hPositive : 0<(n+1)*(d*a.val.length-block.length) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt hShort')
  exact ⟨c,hc.trans (collected_batch_ordered ..),hRep,hType,hs,hSave,(Nat.lt_add_of_pos_right hPositive).trans_eq hSave⟩

end P13.OneHole.Stage5
