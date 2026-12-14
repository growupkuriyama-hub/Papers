import P13.PhysicalCounting.FleischerJackRawSourceFields

/-! A finite control counts the four required zero delimiters before
any allocation. It scans the literal source, saturates at four, and
returns one of two live verdicts at the right input marker. The work
tape and its head are unchanged. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide

def sourceDelimiterStop (p : Fin 7) : Bool := decide (5≤p.val)
def sourceDelimiterBad (p : Fin 7) : Bool := p==6
def sourceDelimiterResult (ok : Bool) : Fin 7 := if ok then 5 else 6

def sourceDelimiterScan : Source 7 1 :=
  ⟨0,fun p a sym _ =>
    if p.val≤4 then
      match a with
      | .leftEnd => .next p sym .right .stay
      | .rightEnd => .next (sourceDelimiterResult (p==4)) sym .stay .stay
      | .bit v => .next ⟨min 4 (p.val+(if v then 0 else 1)),by omega⟩ sym .right .stay
    else .next p sym .stay .stay⟩

private theorem delimiter_before_stop {N : ℕ} (p : Fin 7) (h : p.val≤4)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) :
    atExit sourceDelimiterStop (bankAt p i b t)=false := by
  change decide (5≤p.val)=false
  exact decide_eq_false (by omega)

private theorem delimiter_at_stop {N : ℕ} (ok : Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) :
    atExit sourceDelimiterStop (bankAt (sourceDelimiterResult ok) i b t)=true := by
  change decide (5≤(sourceDelimiterResult ok).val)=true
  cases ok <;> decide

private theorem delimiter_exit_bad (ok : Bool) :
    sourceDelimiterBad (sourceDelimiterResult ok)= !ok := by
  cases ok <;> decide

theorem source_delimiter_suffix_first (raw : List Bool) (k : ℕ) (hk : k≤raw.length)
    (p : Fin 7) (hP : p.val≤4) (b : ℕ) (t : ℕ→Symbol) :
    let N := raw.length
    let x := listInput raw
    let i : Fin (N+2) := ⟨k+1,by omega⟩
    let j : Fin (N+2) := ⟨N+1,by omega⟩
    let q := sourceDelimiterResult (decide (4≤p.val+(raw.drop k).count false))
    let as := List.replicate (N-k+1) (0 : Fin 1)
    FirstExit sourceDelimiterScan x sourceDelimiterStop (bankAt p i b t) as (bankAt q j b t) ∧
    BoundedTrace sourceDelimiterScan x b (bankAt p i b t) as := by
  induction h : raw.length-k generalizing k p with
  | zero =>
    have he : k=raw.length := by omega
    subst k
    have hInput : readInput (listInput raw) (⟨raw.length+1,by omega⟩ : Fin (raw.length+2))=.rightEnd := by
      simp [readInput,show ¬raw.length+1≤raw.length by omega]
    have hp : (p==4)=decide (4≤p.val) := by
      by_cases h4 : p.val=4
      · have he : p=4 := Fin.ext h4
        subst p
        decide
      · have hn : p≠4 := fun h => h4 (congrArg Fin.val h)
        simp [beq_eq_false_iff_ne.mpr hn,show ¬4≤p.val by omega]
    have hStep :
        TwoTrack.step sourceDelimiterScan (listInput raw) (bankAt p ⟨raw.length+1,by omega⟩ b t) 0=
          bankAt (sourceDelimiterResult (decide (4≤p.val))) ⟨raw.length+1,by omega⟩ b t := by
      simp [TwoTrack.step,sourceDelimiterScan,bankAt,hP,hInput,move,moveNat,Counter.put_same,hp]
    simp only [List.drop_length,List.count_nil,Nat.add_zero,Nat.sub_self,List.replicate_succ,List.replicate_zero]
    exact ⟨.more (delimiter_before_stop p hP _ b t) (hStep.symm ▸ .done (delimiter_at_stop _ _ b t)),
      .cons le_rfl (hStep.symm ▸ .nil le_rfl)⟩
  | succ l ih =>
    have hlt : k<raw.length := by omega
    let bit := raw[k]
    let p' : Fin 7 := ⟨min 4 (p.val+(if bit then 0 else 1)),by omega⟩
    let i : Fin (raw.length+2) := ⟨k+1,by omega⟩
    let i' : Fin (raw.length+2) := ⟨(k+1)+1,by omega⟩
    have hInput : readInput (listInput raw) i=.bit bit := by
      simp [i,bit,readInput,listInput,show k+1≤raw.length by omega,List.getElem?_eq_getElem hlt]
    have hStep : TwoTrack.step sourceDelimiterScan (listInput raw) (bankAt p i b t) 0=bankAt p' i' b t := by
      simp [TwoTrack.step,sourceDelimiterScan,bankAt,hP,hInput,move,moveNat,Counter.put_same,
        p',i,i',show k+1<raw.length+1 by omega]
    obtain ⟨hE,hB⟩ := ih (k+1) (by omega) p' (by dsimp [p']; omega) (by omega)
    have hQ : (4≤p'.val+(raw.drop (k+1)).count false) ↔ (4≤p.val+(raw.drop k).count false) := by
      rw [List.drop_eq_getElem_cons hlt]
      change (4≤min 4 (p.val+(if bit then 0 else 1))+(raw.drop (k+1)).count false) ↔
        4≤p.val+(bit::raw.drop (k+1)).count false
      cases bit <;> simp [List.count_cons] <;> omega
    have hC : decide (4≤p'.val+(raw.drop (k+1)).count false)=
        decide (4≤p.val+(raw.drop k).count false) := by
      by_cases h : 4≤p.val+(raw.drop k).count false
      · simp [h,hQ.mpr h]
      · simp [h,show ¬4≤p'.val+(raw.drop (k+1)).count false from fun hn => h (hQ.mp hn)]
    simp only [show raw.length-k+1=(raw.length-(k+1)+1)+1 by omega,List.replicate_succ]
    rw [hC] at hE
    exact ⟨.more (delimiter_before_stop p hP i b t) (hStep.symm ▸ hE),
      .cons le_rfl (hStep.symm ▸ hB)⟩

theorem source_delimiter_scan_first (raw : List Bool) (b : ℕ) (t : ℕ→Symbol) :
    let N := raw.length
    let x := listInput raw
    let j : Fin (N+2) := ⟨N+1,by omega⟩
    let q := sourceDelimiterResult (decide (4≤raw.count false))
    let as := List.replicate (N+2) (0 : Fin 1)
    (sourceDelimiterBad q=false ↔ (parseSourceFields raw).isSome=true) ∧
    FirstExit sourceDelimiterScan x sourceDelimiterStop (bankAt sourceDelimiterScan.initial 0 b t)
      as (bankAt q j b t) ∧
    BoundedTrace sourceDelimiterScan x b (bankAt sourceDelimiterScan.initial 0 b t) as := by
  have hStep : TwoTrack.step sourceDelimiterScan (listInput raw) (bankAt 0 0 b t) 0=
      bankAt 0 1 b t := by
    simp [TwoTrack.step,sourceDelimiterScan,bankAt,readInput,move,moveNat,Counter.put_same,
      Fin.zero_eta,show 0<raw.length+1 by omega]
  obtain ⟨hE,hB⟩ := source_delimiter_suffix_first raw 0 (Nat.zero_le _) 0 (by decide) b t
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [parse_source_some_iff_four_separators,delimiter_exit_bad]
    simp
  · exact .more (delimiter_before_stop 0 (by decide) 0 b t) (hStep.symm ▸ (by
      simpa only [List.drop_zero,Nat.sub_zero,Fin.val_zero,Nat.zero_add] using hE))
  · exact .cons le_rfl (hStep.symm ▸ (by simpa only [Nat.sub_zero] using hB))

end P13.Diagnostics.Indexed.PhysicalAdapter
