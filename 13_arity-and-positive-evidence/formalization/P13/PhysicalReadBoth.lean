import P13.PhysicalObservedBankReturn
import P13.PhysicalBankBitExit

/-! A single physical trace reads the original addressed input and
the addressed bit of the packed source word. Both observations
survive in finite control, the mask is available for a write, and
the underlying source word and input address remain unchanged. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker symbolPC)

abbrev BitWidth := bitMathWidth+ProbeWidth 5
abbrev ReadBothSize (C : ℕ) := LookBackSize C+4*BitWidth

def carriedInput {C : ℕ} (p : Fin (LookBackSize C)) : Fin 4 :=
  match finSumFinEquiv.symm p with
  | .inl _ => 0
  | .inr y => ((finProdFinEquiv (m:=4) (n:=3)).symm y).1

def frameBit : Source (4*BitWidth) 1 := frameSource (fun _ => bankBit) (0 : Fin 4)

def readBothResume {C : ℕ} (p : Fin (LookBackSize C)) : Fin (4*BitWidth) :=
  framePC (carriedInput p) bankBit.initial

def readBoth {C : ℕ} (zero addr scratch : Fin C) : Source (ReadBothSize C) 1 :=
  link (lookBack zero addr scratch) frameBit lookBackExit readBothResume

def readBothExit {C : ℕ} : Fin (ReadBothSize C)→Bool :=
  secondExit (frameExit (fun _ => bankBitExit))

def readBothOutcome {C n : ℕ} (obs : InputSymbol) (old : Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ→Symbol) : Config (ReadBothSize C) n :=
  mapConfig rightPC (mapConfig (framePC (symbolPC obs)) (bankBitSourceEnd i b t old))

private theorem readBoth_resume {C n : ℕ} (obs : InputSymbol) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    resumeConfig (readBothResume (C:=C))
      (mapConfig rightPC (mapConfig (framePC (symbolPC obs)) (returnAt 2 i (b+1) t))) =
      mapConfig (framePC (symbolPC obs)) (bankBitSourceStart i b t) := by
  simp only [resumeConfig,mapConfig,readBothResume,carriedInput,rightPC,returnAt,framePC,
    Equiv.symm_apply_apply]
  rfl

theorem read_both_first {C n : ℕ} (zero addr scratch : Fin C) (hzs : zero≠scratch)
    (x : Fin n→Bool) (I i : Fin (n+2)) (b j : ℕ) (t : ℕ→Symbol)
    (data : List (Row 8)) (heads : List (Row C))
    (hZ : value (column 0 data)=0) (hJ : value (column 1 data)=j)
    (hM : value (column 2 data)=1) (hQ : value (column 5 data)=0)
    (hOne : value (column 6 data)=1) (hCopy : column 3 data=column 7 data) (hFit : j<data.length)
    (hz : value (column zero heads)=0) (ha : value (column addr heads)=I.val)
    (hl : t b=marker) (hd : Rows t (b+1) data)
    (hm : t (b+1+8*data.length)=marker)
    (hh : Rows t (b+1+8*data.length+1) heads)
    (hr : t (b+1+8*data.length+1+C*heads.length)=marker) :
    let L := 8*data.length
    let R := C*heads.length
    let mid := b+1+L
    let cap := mid+1+R
    let w := value (column 7 data)
    let obs := readInput x I
    let start := mapConfig leftPC (mapConfig leftPC (lookupStart addr i (mid+1) t))
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (outData : List (Row 8)) (outHeads : List (Row C)),
      as.length≤(4*R+i.val+7+(I.val+1)*(4*R+3)+1+(L+2))+1+
        ((2*j+1)*(4*L+3)+1+(4*(w/2^j)+2)*(4*L+3)+12) ∧
      BoundedTrace (readBoth zero addr scratch) x cap start as ∧
      FirstExit (readBoth zero addr scratch) x readBothExit start as (readBothOutcome obs (w.testBit j) I b u) ∧
      Rows u (b+1) outData ∧ outData.length=data.length ∧ value (column 2 outData)=2^j ∧
      column 7 outData=column 7 data ∧
      Rows u (mid+1) outHeads ∧ outHeads.length=heads.length ∧
      (∀ p,p≠scratch→column p outHeads=column p heads) ∧
      u b=marker ∧ u mid=marker ∧ u cap=marker := by
  let mid := b+1+8*data.length
  let cap := mid+1+C*heads.length
  obtain ⟨as,t₁,heads₁,hA,hSA,hEA,hData,hHeads,hLen,hKeep,hFrame⟩ :=
    observed_bank_return_first zero addr scratch hzs x I i b t data heads hz ha hl hd hm hh hr
  have hL₁ := (hFrame b (.inl (by omega))).trans hl
  have hM₁ := (hFrame mid (.inl le_rfl)).trans hm
  have hR₁ : t₁ cap=marker := (hFrame cap (.inr (by change b+1+8*data.length+C*heads.length < b+1+8*data.length+1+C*heads.length; omega))).trans hr
  obtain ⟨bs,u,out,hB,hSB,hEB,hRows,hWidth,hMask,_,_,hWord,hF⟩ :=
    bank_bit_first x I b t₁ data j hZ hJ hM hQ hOne hCopy hFit hL₁ hData hM₁
  let tag := symbolPC (readInput x I)
  have hSB' := hSB.mono (l:=cap) (by dsimp [cap,mid]; omega)
  have hFTrace := frameBounded (fun _ : Fin 4 => bankBit) (0 : Fin 4) tag x hSB'
  have hFExit := frameFirstExit (fun _ : Fin 4 => bankBit) (0 : Fin 4) tag x
    (fun _ => bankBitExit) hEB
  have hRes := readBoth_resume (C:=C) (readInput x I) I b t₁
  obtain ⟨hAll,_⟩ := hEA.chain_bounded (lookBack zero addr scratch) frameBit lookBackExit
    readBothResume x (0 : Fin 1) hSA (hRes.symm ▸ hFTrace)
  have hAllExit := linked_first_exit (lookBack zero addr scratch) frameBit lookBackExit
    (frameExit (fun _ => bankBitExit)) readBothResume x (0 : Fin 1) hEA (hRes.symm ▸ hFExit)
  refine ⟨as++0::bs,u,out,heads₁,?_,hAll,hAllExit,hRows,hWidth,hMask,hWord,?_,hLen,hKeep,
    (hF b (.inl le_rfl)).trans hL₁,(hF mid (.inr (by try dsimp [mid]; omega))).trans hM₁,
    (hF cap (.inr (by dsimp [cap,mid]; omega))).trans hR₁⟩
  · rw [List.length_append,List.length_cons]
    omega
  · exact hHeads.congr (fun p hp _ => hF p (.inr (by change b+1+8*data.length+1≤p at hp; omega)))

end P13.Diagnostics.Indexed.PhysicalAdapter
