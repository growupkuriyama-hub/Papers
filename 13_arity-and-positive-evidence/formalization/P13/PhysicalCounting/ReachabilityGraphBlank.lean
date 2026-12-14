import P13.PhysicalCounting.ReachabilityGraphPayload
import P13.PhysicalCounting.FleischerJackBlankEmitter

namespace P13.Diagnostics.ReachabilityDFA
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)
open DiagnosticColumns
def graphSourceDimensions := link blankDfaSource graphDimensionBank.source blankDfaSourceExit
  (fun _ => graphDimensionBank.source.initial)
def graphSourceDimensionsExit : Fin (virtualControls graphSourceDimensions)→Bool := secondExit graphDimensionBank.exit
def graphBlankPrepare := link graphSourceDimensions normalizeQueryHeads graphSourceDimensionsExit
  (fun _ => normalizeQueryHeads.initial)
def graphBlankPrepareExit : Fin (virtualControls graphBlankPrepare)→Bool := secondExit queryHeadsExit
def graphSilentPrep : SourceWriter (virtualControls graphBlankPrepare) 1 :=
  ⟨graphBlankPrepare,fun _ _ _ _ => none⟩
set_option maxHeartbeats 1800000 in
theorem graph_blank_prepare_first {n : ℕ} (e : Fin n→Fin n→Bool) (start target : Fin n) :
    let N := (encodeGraph e start target).length
    let W := diagnosticRegisterWidth (Length.width N)
    let x := listInput (encodeGraph e start target)
    let cap := 128+128*W
    ∃ t ws as, Rows t 128 ws ∧ ws.length=W ∧ t diagnosticOrigin=marker ∧ t cap=marker ∧
      GraphPayloadBank ws n start.val 0 ∧
      FirstExit graphBlankPrepare x graphBlankPrepareExit (TwoTrack.initial graphBlankPrepare) as
        (mapConfig rightPC (mapConfig rightPC (advanceAt (Fin.last 1) 0 128 t))) ∧
      BoundedTrace graphBlankPrepare x cap (TwoTrack.initial graphBlankPrepare) as := by
  let N := (encodeGraph e start target).length
  let W := diagnosticRegisterWidth (Length.width N)
  let x := listInput (encodeGraph e start target)
  let cap := 128+128*W
  let b := diagnosticOrigin
  have hn : 0<n := Nat.zero_lt_of_lt start.isLt
  have hN : n≤N := by dsimp only [N]; rw [encode_graph_length]; omega
  obtain ⟨hW,hFit⟩ := graph_output_fit n N hn hN
  obtain ⟨tA,wA,as,pA,j,hDataA,hLenA,hLA,hRA,hS,hOne,hM,hNo,_,hKeepA,hEA,hBA⟩ :=
    blank_graph_fields_first e start target
  have hz : bankNumbers wA initZero=0 := by
    simpa only [show initZero.val≠0 by decide,if_false] using
      hKeepA initZero (by decide) (by decide) (by decide) (by decide)
  have ho : bankNumbers wA fjOutputOrdinal=0 := by
    simpa only [show fjOutputOrdinal.val≠0 by decide,if_false] using
      hKeepA fjOutputOrdinal (by decide) (by decide) (by decide) (by decide)
  obtain ⟨tB,wB,bs,pB,hDataB,hLenB,hLB,hRB,hStates,hLabels,hWidth,hDiv,hStride,hTrans,hTotal,hKeepB,hEB,hBB⟩ :=
    graph_dimension_first x j b tA wA n hn hNo hz (by rwa [hLenA]) (by rwa [hLenA]) hLA hDataA (by rwa [hLenA])
  have hBank : GraphPayloadBank wB n start.val 0 :=
    ⟨(hKeepB _ (by decide)).trans hNo,(hKeepB _ (by decide)).trans hM,
     (hKeepB _ (by decide)).trans hOne,(hKeepB _ (by decide)).trans hS,
     (hKeepB _ (by decide)).trans hz,hDiv,hStates,hLabels,hWidth,hStride,hTrans,hTotal,
     (hKeepB _ (by decide)).trans ho⟩
  rw [hLenA] at hBB hRB
  have hA := linked_first_exit blankDfaSource graphDimensionBank.source blankDfaSourceExit graphDimensionBank.exit
    (fun _ => graphDimensionBank.source.initial) x (0 : Fin 1) hEA hEB
  obtain ⟨hAB,_⟩ := hEA.chain_bounded blankDfaSource graphDimensionBank.source blankDfaSourceExit
    (fun _ => graphDimensionBank.source.initial) x (0 : Fin 1) hBA hBB
  have hb : b+1≤cap := by change 128≤128+128*W; omega
  obtain ⟨cs,_,hCS,hCE⟩ := query_heads_return x j b tB hb
  have hMid : resumeConfig (fun (_ : Fin (virtualControls graphSourceDimensions)) => normalizeQueryHeads.initial)
      (mapConfig rightPC (bankAt pB j b tB))=mapConfig leftPC (Counter.rewindConfig 0 j b tB) := rfl
  have hE := linked_first_exit graphSourceDimensions normalizeQueryHeads graphSourceDimensionsExit queryHeadsExit
    (fun _ => normalizeQueryHeads.initial) x (0 : Fin 1) hA (hMid.symm ▸ hCE)
  obtain ⟨hB,_⟩ := hA.chain_bounded graphSourceDimensions normalizeQueryHeads graphSourceDimensionsExit
    (fun _ => normalizeQueryHeads.initial) x (0 : Fin 1) hAB (hMid.symm ▸ hCS)
  exact ⟨tB,wB,_,hDataB,hLenB.trans hLenA,hLB,hRB,hBank,hE,hB⟩


end P13.Diagnostics.ReachabilityDFA
