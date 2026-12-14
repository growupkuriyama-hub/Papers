import P13.DiagonalBatchReplay
import P13.Stage5ConsecutiveBatch
import P13.GuardedGroupBound

/-! Appendix C.1's actual start-to-start cuts. This is a single
ordered list of disjoint edits of the original parse, not merely
a word in the same distribution. -/
namespace P13.OneHole.Stage5
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N : Type*} {G : BinaryCFG N A} {X Y : N} {p : Parse G X}

theorem batchDistances_snoc (q : ℕ→ℕ) (i k : ℕ) :
    batchDistances q i (k+1)=batchDistances q i k++[q (i+k+1)-q (i+k)] := by
  simp only [batchDistances,←List.range'_append_1,List.map_append,List.range'_one,
    List.map_cons,List.map_nil]

set_option maxHeartbeats 950000 in
theorem literal_consecutive_replay (a : PosWord A) (z : Word A)
    {pre post : List A} {R : ℕ} (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (g : ℕ→GuardedFrame p Y a.val.toList R pre.length) (q : ℕ→ℕ) (alt : Parse G Y)
    {w d i m : ℕ} (hw : w≤d)
    (hFrames : ∀ j, 0<j → j≤m → (g (i+j)).lo=pre.length+q (i+j)*a.val.length ∧
      (g (i+j)).hi=pre.length+(q (i+j)+w)*a.val.length ∧
      paddedReplacement (g (i+j)).frame alt=z.toList)
    (hFit : ∀ j≤m, q (i+j+1)≤R)
    (hGap : ∀ j≤m, q (i+j)+d≤q (i+j+1)) :
    ∃ c : ParseChange p (pre.length+q i*a.val.length)
        (pre.length+q (i+m+1)*a.val.length),
      FreeMonoid.ofList c.factor=
        consecutiveBatch a.val (z*a.val^(d-w)) d (q (i+1)-q i) (batchDistances q (i+1) m) := by
  let cut (k : ℕ) := pre.length+q k*a.val.length
  induction m with
  | zero =>
    have hstep : q i≤q (i+1) := by
      have hh := hGap 0 (Nat.zero_le _)
      simp only [Nat.add_zero] at hh
      omega
    have hfit : q (i+1)≤R := by simpa only [Nat.add_zero] using hFit 0 le_rfl
    have hFirst := unchanged_aligned_power p pre a.val.toList post R (q i) (q (i+1)-q i)
      hWord (by rwa [Nat.add_sub_of_le hstep])
    rw [Nat.add_sub_of_le hstep] at hFirst
    change (ParseChange.unchanged p (pre.length+q i*a.val.length)
      (pre.length+q (i+1)*a.val.length)).factor=powerWord a.val.toList (q (i+1)-q i) at hFirst
    refine ⟨ParseChange.unchanged p (cut i) (cut (i+0+1)),?_⟩
    simp only [cut,Nat.add_zero,hFirst,powerWord_ofList,FreeMonoid.ofList_toList,
      consecutiveBatch,batchDistances,List.range'_zero,List.map_nil,List.foldl_nil]
  | succ m ih =>
    obtain ⟨old,hold⟩ := ih (fun j h hj => hFrames j h (hj.trans (Nat.le_succ _)))
      (fun j hj => hFit j (hj.trans (Nat.le_succ _)))
      (fun j hj => hGap j (hj.trans (Nat.le_succ _)))
    let J := i+m+1
    let gap := q (J+1)-q J
    have hgap : q J+d≤q (J+1) := by
      simpa only [J,Nat.add_assoc] using hGap (m+1) le_rfl
    have he : q J+gap=q (J+1) := Nat.add_sub_of_le (by omega)
    have hfit : q J+gap≤R := by
      rw [he]
      simpa only [J,Nat.add_assoc] using hFit (m+1) le_rfl
    obtain ⟨hl,hr,hz⟩ := hFrames (m+1) (by omega) le_rfl
    have hl' : (g J).lo=cut J := by simpa only [J,cut,Nat.add_assoc] using hl
    have hr' : (g J).hi=pre.length+(q J+w)*a.val.length := by
      simpa only [J,Nat.add_assoc] using hr
    have hz' : paddedReplacement (g J).frame alt=z.toList := by
      simpa only [J,Nat.add_assoc] using hz
    obtain ⟨edit,hedit⟩ := guard_end_with_old_copies a z hWord (g J) alt hz'
      (hw.trans (by unfold gap; omega)) hfit hl' hr'
    have cast_factor {l r l' r' : ℕ} (h : l=l') (k : r=r')
        (e : ParseChange p l r) :
        (show ParseChange p l' r' from k ▸ h ▸ e).factor=e.factor := by
      cases h
      cases k
      rfl
    have hJ : J+1=i+(m+1)+1 := by unfold J; omega
    have hright : pre.length+(q J+gap)*a.val.length=cut (i+(m+1)+1) := by
      rw [he,hJ]
    let new : ParseChange p (cut J) (cut (i+(m+1)+1)) := hright ▸ hl' ▸ edit
    have hnew : FreeMonoid.ofList new.factor=z*a.val^(gap-w) := by
      rw [show new.factor=edit.factor from cast_factor hl' hright edit,hedit]
    have first_le (k : ℕ) (hk : k≤m+2) : q i≤q (i+k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have h := hGap k (by omega)
        exact (ih (by omega)).trans (Nat.le_trans (Nat.le_add_right _ _) h)
    have hL : cut i≤cut J :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (first_le (m+1) (by omega))) _
    have hR : cut J≤cut (i+(m+1)+1) := by
      rw [←hJ]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    refine ⟨old.append new hL hR,?_⟩
    have hdist : batchDistances q (i+1) (m+1)=batchDistances q (i+1) m++[gap] := by
      rw [batchDistances_snoc]
      simp only [gap,J,Nat.add_assoc,Nat.add_comm 1 m]
    rw [ParseChange.factor_append,FreeMonoid.ofList_append,hold,hnew,hdist]
    simp only [consecutiveBatch,List.foldl_append,List.foldl_cons,List.foldl_nil]
    have hp : a.val^(d-w)*a.val^(gap-d)=a.val^(gap-w) := by
      rw [←pow_add,show d-w+(gap-d)=gap-w by unfold gap; omega]
    rw [←hp]
    simp only [mul_assoc]

variable {M : Type*} [Semigroup M]

set_option maxHeartbeats 1000000 in
/-- The actual factor has all three properties of the common bound,
and strictly shortens the exact interval from its first to last cut. -/
theorem consecutive_replay_certificate (a : PosWord A) (z : Word A)
    {pre post : List A} {R : ℕ} (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (g : ℕ→GuardedFrame p Y a.val.toList R pre.length) (q : ℕ→ℕ) (alt : Parse G Y)
    {w d i m : ℕ} (hw : w≤d)
    (hFrames : ∀ j, 0<j → j≤m → (g (i+j)).lo=pre.length+q (i+j)*a.val.length ∧
      (g (i+j)).hi=pre.length+(q (i+j)+w)*a.val.length ∧
      paddedReplacement (g (i+j)).frame alt=z.toList)
    (hFit : ∀ j≤m, q (i+j+1)≤R)
    (hGap : ∀ j≤m, q (i+j)+d≤q (i+j+1))
    (hm : 0<m) (hShort : z.length<w*a.val.length)
    (s : PosWord A →ₙ* M)
    (hL : extendTyping s a.val*extendTyping s (z*a.val^(d-w))=extendTyping s (z*a.val^(d-w)))
    (hR : extendTyping s (z*a.val^(d-w))*extendTyping s a.val=extendTyping s (z*a.val^(d-w)))
    (hp : WordDist G.lang ((z*a.val^(d-w))*a.val^d) (a.val^d*(z*a.val^(d-w))))
    (hComm : ∀ j, 0<j → j≤m →
      let D := q (i+j+1)-q (i+j)
      WordDist G.lang ((z*a.val^(d-w))*a.val^D) (a.val^D*(z*a.val^(d-w)))) :
    let ds := batchDistances q (i+1) m
    let block := z*a.val^(d-w)
    let u := q (i+1)-q i+(ds.map (·-d)).sum
    ∃ c : ParseChange p (pre.length+q i*a.val.length) (pre.length+q (i+m+1)*a.val.length),
      TypedLengthDist s G.lang (FreeMonoid.ofList c.factor) (a.val^u*block^m) ∧
      q i+u+m*d=q (i+m+1) ∧
      c.factor.length+m*(d*a.val.length-block.length)=(q (i+m+1)-q i)*a.val.length ∧
      c.factor.length<(q (i+m+1)-q i)*a.val.length := by
  let ds := batchDistances q (i+1) m
  let block := z*a.val^(d-w)
  let h := q (i+1)-q i
  let u := h+(ds.map (·-d)).sum
  have hlen : ds.length=m := by simp [ds,batchDistances]
  have hbase : d≤h := by
    have t := hGap 0 (Nat.zero_le _)
    dsimp only [h]
    simp only [Nat.add_zero] at t
    omega
  have step (j : ℕ) (hj : j<m) : q (i+1+j)+d≤q (i+1+(j+1)) := by
    rw [show i+1+j=i+(j+1) by omega,show i+1+(j+1)=i+(j+1)+1 by omega]
    exact hGap (j+1) (by omega)
  have hdist (v : ℕ) (hv : v∈ds) : d≤v ∧ WordDist G.lang (block*a.val^v) (a.val^v*block) := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    obtain ⟨k,hk,hr⟩ := List.mem_range'.mp hj
    simp only [Nat.one_mul] at hr
    rw [hr]
    refine ⟨?_,?_⟩
    · have hs := step k hk
      rw [←Nat.add_assoc] at hs
      omega
    · have h := hComm (k+1) (by omega) (by omega)
      rw [show i+1+k+1=i+(k+1)+1 by omega,show i+1+k=i+(k+1) by omega]
      exact h
  have hEndpoints : q (i+1)+ds.sum=q (i+m+1) := by
    have telescopes (j k : ℕ) (hs : ∀ r<k, q (j+r)≤q (j+r+1)) :
        q j+(batchDistances q j k).sum=q (j+k) := by
      induction k with
      | zero => simp [batchDistances]
      | succ k ih =>
        rw [batchDistances_snoc,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,←Nat.add_assoc,
          ih (fun r hr => hs r (by omega)), Nat.add_sub_of_le (hs k (by omega))]
        rw [Nat.add_assoc]
    have he := telescopes (i+1) m (fun j hj => (Nat.le_add_right _ _).trans (by
      simpa only [Nat.add_assoc] using step j hj))
    change q (i+1)+ds.sum=q (i+1+m) at he
    rwa [show i+1+m=i+m+1 by omega] at he
  have hPhysical : h+ds.sum=q (i+m+1)-q i := by
    unfold h
    have hlo := hGap 0 (Nat.zero_le _)
    simp only [Nat.add_zero] at hlo
    omega
  have hSum (ls : List ℕ) (hMin : ∀ t∈ls, d≤t) :
      (ls.map (·-d)).sum+ls.length*d=ls.sum := by
    induction ls with
    | nil => simp
    | cons v vs ih =>
      have hv := hMin v List.mem_cons_self
      have hTail := ih (fun t ht => hMin t (List.mem_cons_of_mem _ ht))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have hSpan' : q i+u+m*d=q (i+m+1) := by
    have hg := hSum ds (fun t ht => (hdist t ht).1)
    rw [hlen] at hg
    have hq := hGap 0 (Nat.zero_le _)
    simp only [Nat.add_zero] at hq
    unfold u h
    omega
  have word_length_pow (a : Word A) (k : ℕ) : (a^k).length=k*a.length := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,FreeMonoid.length_mul,ih,Nat.succ_mul]
  have hShort' : block.length<d*a.val.length := by
    unfold block
    rw [FreeMonoid.length_mul,word_length_pow]
    rw [show d*a.val.length=w*a.val.length+(d-w)*a.val.length by
      rw [←Nat.add_mul,Nat.add_sub_of_le hw]]
    exact Nat.add_lt_add_right hShort _
  obtain ⟨c,hc⟩ := literal_consecutive_replay a z hWord g q alt hw hFrames hFit hGap
  change FreeMonoid.ofList c.factor=consecutiveBatch a.val block d h ds at hc
  have hm' : 0<ds.length := hlen ▸ hm
  have hd := consecutive_collect a.val block hbase ds hp hdist
  have hT := consecutive_batch_type (extendTyping s) a.val block d h ds hm' hL hR
  have hW := consecutive_batch_weight FreeMonoid.length (by simp)
    (fun x y => FreeMonoid.length_mul x y) a.val block d h ds
  obtain ⟨debit,positive⟩ := consecutive_batch_exact_debit FreeMonoid.length (by simp)
    (fun x y => FreeMonoid.length_mul x y) a.val block d h ds
    (fun k hk => (hdist k hk).1) hShort' hm'
  rw [←hc,hlen,hPhysical] at debit
  rw [hlen] at positive
  refine ⟨c,⟨?_,?_,?_⟩,hSpan',debit,(Nat.lt_add_of_pos_right positive).trans_eq debit⟩
  · rw [hc]
    rw [hlen] at hd
    exact hd
  · rw [hc,hT,hlen,collected_form_type _ _ _ _ hm hL]
  · change (FreeMonoid.ofList c.factor).length=(a.val^u*block^m).length
    rw [hc,hW,hlen]
    simp only [FreeMonoid.length_mul,word_length_pow, u, h]


end P13.OneHole.Stage5
