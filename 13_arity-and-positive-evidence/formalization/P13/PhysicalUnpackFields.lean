import P13.PhysicalDivBankFirst
import P13.PackedOrdinalArithmetic
import P13.PhysicalFirstExitLink

/-! Three linked physical divisions decode an active configuration
ordinal after removing the two reserved terminal codes. Values in
the remainder and quotient columns are exactly the original source
fields, with no separate decoding RAM or input oracle. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

private def wordSelect : Fin 5↪Fin 10 :=
  ⟨![3,2,9,6,0],by decide⟩
private def workSelect : Fin 5↪Fin 10 :=
  ⟨![4,6,9,7,0],by decide⟩
private def inputSelect : Fin 5↪Fin 10 :=
  ⟨![5,7,9,8,0],by decide⟩

abbrev UnpackPartSize := 5*Wide.size 10
abbrev UnpackSize := UnpackPartSize+(UnpackPartSize+UnpackPartSize)

def unpackWord : Driver 10 5 1 := liftDriver wordSelect divDriver
def unpackWorkHead : Driver 10 5 1 := liftDriver workSelect divDriver
def unpackInputHead : Driver 10 5 1 := liftDriver inputSelect divDriver

def unpackTail : Source (UnpackPartSize+UnpackPartSize) 1 :=
  link (drive unpackWorkHead) (drive unpackInputHead) (nodeExit divDone)
    (fun _ => (drive unpackInputHead).initial)

def unpackFields : Source UnpackSize 1 :=
  link (drive unpackWord) unpackTail (nodeExit divDone) (fun _ => unpackTail.initial)

def unpackExit : Fin UnpackSize→Bool := secondExit (secondExit (nodeExit divDone))

private theorem absent (f : Fin 5↪Fin 10) (p : Fin 10) (ha : ∀ i, f i≠p) : p∉Set.range f :=
  fun ⟨i,he⟩ => ha i he

theorem unpack_fields_first {q n k : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 10)) (s : Fin q) (I : Fin (n+2))
    (J : Fin (k+1)) (word : Fin (2^(k+1)))
    (hOne : value (column 0 ws)=1)
    (hRaw : value (column 2 ws)=(activeRank s I J word).val-2)
    (hW : value (column 3 ws)=2^(k+1)) (hJ : value (column 4 ws)=k+1) (hI : value (column 5 ws)=n+2)
    (h6 : value (column 6 ws)=0) (h7 : value (column 7 ws)=0) (h8 : value (column 8 ws)=0)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+10*ws.length)=marker) :
    let raw := (activeRank s I J word).val-2
    let r₁ := raw/2^(k+1)
    let r₂ := r₁/(k+1)
    let cap := b+1+10*ws.length
    let start := mapConfig leftPC (driveStart unpackWord 0 i (b+1) t)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row 10)),
      as.length≤(4*r₁+2)*(4*(10*ws.length)+3)+1+
        ((4*r₂+2)*(4*(10*ws.length)+3)+1+(4*s.val+2)*(4*(10*ws.length)+3)) ∧
      BoundedTrace unpackFields x cap start as ∧
      FirstExit unpackFields x unpackExit start as
        (mapConfig rightPC (mapConfig rightPC (driveStart unpackInputHead 4 i (b+1) u))) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column 2 out)=word.val ∧ value (column 6 out)=J.val ∧
      value (column 7 out)=I.val ∧ value (column 8 out)=s.val := by
  let raw := (activeRank s I J word).val-2
  let r₁ := raw/2^(k+1)
  let r₂ := r₁/(k+1)
  obtain ⟨hWord,hWork,hInput,hState⟩ := activeRank_divmod s I J word
  change raw%2^(k+1)=word.val at hWord
  change r₁%(k+1)=J.val at hWork
  change r₂%(n+2)=I.val at hInput
  change r₂/(n+2)=s.val at hState
  have hFitW : value (column (wordSelect 3) ws)+value (column (wordSelect 1) ws)/
      value (column (wordSelect 0) ws)<2^ws.length := by
    change value (column 6 ws)+value (column 2 ws)/value (column 3 ws)<2^ws.length
    rw [h6,Nat.zero_add]
    exact (Nat.div_le_self ..).trans_lt (column_value_fits 2 ws)
  obtain ⟨as,t₁,u₁,hA,hAS,hAE,hR₁,hL₁,hRemW,hQW,_,hOne₁,hKeep₁,hLeft₁,hRight₁⟩ :=
    bank_division_first wordSelect x i b t ws (show 0<value (column 3 ws) by rw [hW]; exact Nat.two_pow_pos _)
      hOne hFitW hl hw hr
  change value (column 2 u₁)=value (column 2 ws)%value (column 3 ws) at hRemW
  change value (column 6 u₁)=value (column 6 ws)+value (column 2 ws)/value (column 3 ws) at hQW
  rw [hRaw,hW,hWord] at hRemW
  rw [h6,hRaw,hW,Nat.zero_add] at hQW
  change column 0 u₁=column 0 ws at hOne₁
  have hKeepJ := hKeep₁ 4 (absent wordSelect 4 (by decide))
  have hKeepI := hKeep₁ 5 (absent wordSelect 5 (by decide))
  have hKeep7 := hKeep₁ 7 (absent wordSelect 7 (by decide))
  have hKeep8 := hKeep₁ 8 (absent wordSelect 8 (by decide))
  have hRight₁' : t₁ (b+1+10*u₁.length)=marker := by rw [hL₁]; exact hRight₁
  have hFitJ : value (column (workSelect 3) u₁)+value (column (workSelect 1) u₁)/
      value (column (workSelect 0) u₁)<2^u₁.length := by
    change value (column 7 u₁)+value (column 6 u₁)/value (column 4 u₁)<2^u₁.length
    rw [hKeep7,h7,Nat.zero_add]
    exact (Nat.div_le_self ..).trans_lt (column_value_fits 6 u₁)
  obtain ⟨bs,t₂,u₂,hB,hBS,hBE,hR₂,hL₂,hRemJ,hQJ,_,hOne₂,hKeep₂,hLeft₂,hRight₂⟩ :=
    bank_division_first workSelect x i b t₁ u₁
      (show 0<value (column 4 u₁) by rw [hKeepJ,hJ]; omega)
      (show value (column 0 u₁)=1 by rw [hOne₁,hOne]) hFitJ hLeft₁ hR₁ hRight₁'
  change value (column 6 u₂)=value (column 6 u₁)%value (column 4 u₁) at hRemJ
  change value (column 7 u₂)=value (column 7 u₁)+value (column 6 u₁)/value (column 4 u₁) at hQJ
  rw [hQW,hKeepJ,hJ,hWork] at hRemJ
  rw [hKeep7,h7,hQW,hKeepJ,hJ,Nat.zero_add] at hQJ
  change column 0 u₂=column 0 u₁ at hOne₂
  have hKeepI₂ := (hKeep₂ 5 (absent workSelect 5 (by decide))).trans hKeepI
  have hKeep8₂ := (hKeep₂ 8 (absent workSelect 8 (by decide))).trans hKeep8
  have hRight₂' : t₂ (b+1+10*u₂.length)=marker := by rw [hL₂]; exact hRight₂
  have hFitI : value (column (inputSelect 3) u₂)+value (column (inputSelect 1) u₂)/
      value (column (inputSelect 0) u₂)<2^u₂.length := by
    change value (column 8 u₂)+value (column 7 u₂)/value (column 5 u₂)<2^u₂.length
    rw [hKeep8₂,h8,Nat.zero_add]
    exact (Nat.div_le_self ..).trans_lt (column_value_fits 7 u₂)
  obtain ⟨cs,u,out,hC,hCS,hCE,hR₃,hL₃,hRemI,hQI,_,_,hKeep₃,_,_⟩ :=
    bank_division_first inputSelect x i b t₂ u₂
      (show 0<value (column 5 u₂) by rw [hKeepI₂,hI]; omega)
      (show value (column 0 u₂)=1 by rw [hOne₂,hOne₁,hOne]) hFitI hLeft₂ hR₂ hRight₂'
  change value (column 7 out)=value (column 7 u₂)%value (column 5 u₂) at hRemI
  change value (column 8 out)=value (column 8 u₂)+value (column 7 u₂)/value (column 5 u₂) at hQI
  rw [hQJ,hKeepI₂,hI,hInput] at hRemI
  rw [hKeep8₂,h8,hQJ,hKeepI₂,hI,hState,Nat.zero_add] at hQI
  have hWordFinal := (congrArg value ((hKeep₃ 2 (absent inputSelect 2 (by decide))).trans
    (hKeep₂ 2 (absent workSelect 2 (by decide))))).trans hRemW
  have hWorkFinal := (congrArg value (hKeep₃ 6 (absent inputSelect 6 (by decide)))).trans hRemJ
  change as.length≤(4*(value (column 2 ws)/value (column 3 ws))+2)*(4*(10*ws.length)+3) at hA
  change bs.length≤(4*(value (column 6 u₁)/value (column 4 u₁))+2)*(4*(10*u₁.length)+3) at hB
  change cs.length≤(4*(value (column 7 u₂)/value (column 5 u₂))+2)*(4*(10*u₂.length)+3) at hC
  rw [hRaw,hW] at hA
  rw [hQW,hKeepJ,hJ,hL₁] at hB
  rw [hQJ,hKeepI₂,hI,hState,hL₂,hL₁] at hC
  rw [hL₁] at hBS
  rw [hL₂,hL₁] at hCS
  let up₂ := fun (_ : Fin UnpackPartSize) => (drive unpackInputHead).initial
  have hUp₂ : resumeConfig up₂ (driveStart unpackWorkHead 4 i (b+1) t₂)=
      driveStart unpackInputHead 0 i (b+1) t₂ := rfl
  obtain ⟨hTail,_⟩ := hBE.chain_bounded (drive unpackWorkHead) (drive unpackInputHead)
    (nodeExit divDone) up₂ x (0 : Fin 1) hBS (hUp₂.symm ▸ hCS)
  have hTailE := linked_first_exit (drive unpackWorkHead) (drive unpackInputHead) (nodeExit divDone)
    (nodeExit divDone) up₂ x (0 : Fin 1) hBE (hUp₂.symm ▸ hCE)
  let up₁ := fun (_ : Fin UnpackPartSize) => unpackTail.initial
  have hUp₁ : resumeConfig up₁ (driveStart unpackWord 4 i (b+1) t₁)=
      mapConfig leftPC (driveStart unpackWorkHead 0 i (b+1) t₁) := rfl
  obtain ⟨hAll,_⟩ := hAE.chain_bounded (drive unpackWord) unpackTail (nodeExit divDone)
    up₁ x (0 : Fin 1) hAS (hUp₁.symm ▸ hTail)
  have hAllE := linked_first_exit (drive unpackWord) unpackTail (nodeExit divDone) (secondExit (nodeExit divDone))
    up₁ x (0 : Fin 1) hAE (hUp₁.symm ▸ hTailE)
  refine ⟨as++0::(bs++0::cs),u,out,?_,hAll,hAllE,hR₃,(hL₃.trans hL₂).trans hL₁,
    hWordFinal,hWorkFinal,hRemI,hQI⟩
  simp only [List.length_append,List.length_cons]
  change as.length≤(4*r₁+2)*(4*(10*ws.length)+3) at hA
  change bs.length≤(4*r₂+2)*(4*(10*ws.length)+3) at hB
  change as.length+((bs.length+(cs.length+1))+1)≤
    (4*r₁+2)*(4*(10*ws.length)+3)+1+((4*r₂+2)*(4*(10*ws.length)+3)+1+(4*s.val+2)*(4*(10*ws.length)+3))
  omega

end P13.Diagnostics.Indexed.PhysicalAdapter
