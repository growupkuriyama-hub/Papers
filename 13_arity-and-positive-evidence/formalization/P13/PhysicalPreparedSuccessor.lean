import P13.PhysicalSuccessorLink

/-! One physical successor from a prepared representation of a
source configuration. Input and work observations are read rather
than supplied. For a live instruction the prepared mask is used
exactly once, then the recorded heads move or report boundary
failure. The returned columns and tag identify the source successor. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def preparedSuccessorEntry {C q n : ℕ} (addr : Fin C) (i : Fin (n+2)) (middle : ℕ) (t : ℕ→Symbol) :
    Config (SuccessorSize C q) n :=
  mapConfig leftPC (mapConfig leftPC (mapConfig leftPC (mapConfig leftPC (lookupStart addr i (middle+1) t))))

theorem packed_next_outcome {q c n k : ℕ} (M : Program q c) (x : Fin n→Bool)
    (a : Fin c) (s s' : Fin q) (I : Fin (n+2)) (J : Fin (k+1)) (word : Fin (2^(k+1)))
    (v : Bool) (di dj : Direction)
    (h : M.action s (readInput x I) (word.val.testBit J.val) a=.next s' v di dj) :
    packedOrdinalStep M x (activeRank s I J word) a=nextRank s' v di dj I J word := by
  have he : inputAddress (packedCodec q n k (activeRank s I J word))=I := by rw [activeRank_decode]; rfl
  rw [←rankTick_exact,he]
  cases hI : move di I with
  | none =>
    simp only [nextRank,hI]
    exact rankTick_overrun M (readInput x I) s s' I J word a v di dj h (.inl hI)
  | some I' =>
    cases hJ : move dj J with
    | none =>
      simp only [nextRank,hI,hJ]
      exact rankTick_overrun M (readInput x I) s s' I J word a v di dj h (.inr hJ)
    | some J' =>
      simp only [nextRank,hI,hJ]
      exact rankTick_next M (readInput x I) s s' I I' J J' word a v di dj h hI hJ

private theorem successorFirstRead {q c n : ℕ} {M : Source q c} {x : Fin n→Bool}
    {stop : Fin q→Bool} {s u : Config q n} {as : List (Fin c)}
    (h : FirstExit M x stop s as u) : read (TwoTrack.step M x) s as=u := by
  induction h with
  | done => rfl
  | more _ _ ih => exact ih

theorem prepared_live_successor {C q c n k : ℕ} (sel : Fin 6↪Fin C) (zero addr scratch : Fin C)
    (hZS : zero≠scratch) (outside : ∀ p,scratch≠sel p)
    (M : Program q c) (x : Fin n→Bool) (a : Fin c) (s s' : Fin q)
    (i I : Fin (n+2)) (J : Fin (k+1)) (word : Fin (2^(k+1))) (v : Bool) (di dj : Direction)
    (hInstruction : M.action s (readInput x I) (word.val.testBit J.val) a=.next s' v di dj)
    (b : ℕ) (t : ℕ→Symbol) (data : List (Row 8)) (heads : List (Row C))
    (hZ : value (column 0 data)=0) (hI : value (column 1 data)=J.val)
    (hM : value (column 2 data)=1) (hQ : value (column 5 data)=0) (hOne : value (column 6 data)=1)
    (hCopy : column 3 data=column 7 data) (hWord : value (column 7 data)=word.val) (hFit : k+1≤data.length)
    (hZero : value (column zero heads)=0) (hAddr : value (column addr heads)=I.val)
    (hOneH : value (column (sel 0) heads)=1) (hi : value (column (sel 1) heads)=I.val)
    (hNi : value (column (sel 2) heads)=n+2) (hj : value (column (sel 3) heads)=J.val)
    (hNj : value (column (sel 4) heads)=k+1)
    (hl : t b=marker) (hd : Rows t (b+1) data) (hm : t (b+1+8*data.length)=marker)
    (hh : Rows t (b+1+8*data.length+1) heads) (hr : t (b+1+8*data.length+1+C*heads.length)=marker) :
    let L := 8*data.length
    let R := C*heads.length
    let mid := b+1+L
    let cap := mid+1+R
    let old := word.val.testBit J.val
    let inst : Instruction q := .next s' v di dj
    let P := physicalSuccessor sel zero addr scratch M s
    let start := preparedSuccessorEntry (q:=q) addr i mid t
    let readTime := (4*R+i.val+7+(I.val+1)*(4*R+3)+1+(L+2))+1+
      ((2*J.val+1)*(4*L+3)+1+(4*(word.val/2^J.val)+2)*(4*L+3)+12)
    let writeTime := (4*L+3)+1+(L+1)+1+(6*(4*R+3)+1)
    ∃ (as : List (Fin c)) (u : ℕ→Symbol) (outData : List (Row 8)) (outHeads : List (Row C)),
      as.length≤4*(readTime+2+1+writeTime) ∧
      Within (compile P) x (2*cap+1) (encode start) as ∧
      read (unboundedStep (compile P) x) (encode start) as=
        encode (physicalSuccessorEnd old inst (observedUpdateEnd sel di dj I mid u I J)) ∧
      Rows u (b+1) outData ∧ outData.length=data.length ∧
      value (column 7 outData)=(packedWrite word J v).val ∧
      Rows u (mid+1) outHeads ∧ outHeads.length=heads.length ∧
      (∀ I',move di I=some I'→value (column (sel 1) outHeads)=I'.val) ∧
      (match move di I with
        | none => column (sel 3) outHeads=column (sel 3) heads
        | some _ => ∀ J',move dj J=some J'→value (column (sel 3) outHeads)=J'.val) ∧
      packedOrdinalStep M x (activeRank s I J word) a=nextRank s' v di dj I J word := by
  let old := word.val.testBit J.val
  let inst : Instruction q := .next s' v di dj
  let mid := b+1+8*data.length
  let B := mid+1+C*heads.length
  obtain ⟨as,t₁,d₁,h₁,hA,hSA,hEA,hD,hLen,hMask,hSave,hH,hLenH,hKeep,hL,hM,hR⟩ :=
    read_both_first zero addr scratch hZS x I i b J.val t data heads hZ hI hM hQ hOne hCopy
      (J.isLt.trans_le hFit) hZero hAddr hl hd hm hh hr
  rw [hWord] at hA hEA
  have hCap : b+1≤B := by dsimp [B,mid]; omega
  obtain ⟨hDisp,hDispE⟩ := observed_dispatch_first zero addr scratch M x a s
    (readInput x I) old I b t₁ hCap hSA hEA
  rw [hInstruction] at hDispE
  have hKeepV (p : Fin 6) : value (column (sel p) h₁)=value (column (sel p) heads) :=
    congrArg value (hKeep _ (Ne.symm (outside p)))
  have hMR : t₁ (b+1+8*d₁.length)=marker := by rw [hLen]; exact hM
  have hHR : Rows t₁ (b+1+8*d₁.length+1) h₁ := by rw [hLen]; exact hH
  have hRR : t₁ (b+1+8*d₁.length+1+C*h₁.length)=marker := by rw [hLen,hLenH]; exact hR
  obtain ⟨bs,u,d₂,h₂,hB,hSB,hEB,hData,hLenD,hWrite,hHeads,hLenH₂,hVI,hVJ,_⟩ :=
    observed_update_first sel x I I J v di dj word b t₁ d₁ h₁ hMask ((congrArg value hSave).trans hWord)
      (hLen.symm ▸ hFit) ((hKeepV 0).trans hOneH) ((hKeepV 1).trans hi)
      ((hKeepV 2).trans hNi) ((hKeepV 3).trans hj) ((hKeepV 4).trans hNj) hL hD hMR hHR hRR
  rw [hLen,hLenH] at hB hSB
  rw [hLen] at hEB hHeads
  have hPost := post_live_trace sel old v s' di dj x hSB
  have hPostE := post_live_first sel old v s' di dj x hEB
  rw [←post_live_start sel old v s' di dj I b t₁] at hPost hPostE
  obtain ⟨hTotal,hTotalE⟩ := successor_link_first sel zero addr scratch M s x a old inst I b t₁
    hDisp hDispE hPost hPostE
  refine ⟨_,u,d₂,h₂,?_,hTotal.expand,?_,hData,hLenD.trans hLen,hWrite,hHeads,hLenH₂.trans hLenH,
    hVI,?_,packed_next_outcome M x a s s' I J word v di dj hInstruction⟩
  · simp only [Counter.expand_length,List.length_append,List.length_cons,List.length_map,List.length_nil]
    apply Nat.mul_le_mul_left
    omega
  · rw [read_expand]
    exact congrArg encode (successorFirstRead hTotalE)
  · cases hh : move di I with
    | none =>
      simp only [hh] at hVJ ⊢
      exact hVJ.trans (hKeep _ (Ne.symm (outside 3)))
    | some I' =>
      simpa only [hh] using hVJ

end P13.Diagnostics.Indexed.PhysicalAdapter
