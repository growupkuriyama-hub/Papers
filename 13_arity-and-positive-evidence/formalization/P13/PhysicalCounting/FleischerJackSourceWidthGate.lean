import P13.PhysicalCounting.FleischerJackCanonicalWidth
import P13.PhysicalCounting.FleischerJackSourceLengthCompare
import P13.PhysicalCounting.DiagnosticWidthGuardedTest

/-! Accept an arbitrary continuation only at the exact width of the
source codec. Restore the target sweep's five scratch columns before
entering that continuation. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.CommandLoop
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def checkedSourceWidthCompare {r : ℕ} (K : Source r 2) :=
  link (singleChoice (alignedCompare initW widthLo) 2) (pad (Nat.le_succ r) K)
    alignedCompareExit (guardPC (fun p => !alignedCompareBad p) (fun _ => K.initial))

def sourceWidthThen {r : ℕ} (K : Source r 2) :=
  let A := sourceCanonicalWidth
  let C := bankPlan clearWidthPlan
  bankThen A.source A.exit (checkedSourceWidthCompare (bankThen C.source C.exit K))

set_option maxHeartbeats 700000 in
theorem source_width_then_frame {N r : ℕ} (K : Source r 2) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (hl : t b=marker)
    (hRows : Rows t (b+1) ws) (hr : t (b+1+128*ws.length)=marker)
    (hz : bankNumbers ws initZero=0) (hn : 0<bankNumbers ws initN)
    (hFit : Length.width (bankNumbers ws initN-1)<ws.length) :
    let cap := b+1+128*ws.length
    ∃ (u : ℕ→Symbol) (zs : List (Row 128)),
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      (∀ k,WidthTemporary k→bankNumbers zs k=0) ∧
      (∀ k,¬WidthTemporary k → k≠sourceFlagUnit → bankNumbers zs k=bankNumbers ws k) ∧
      (BankAccepts (sourceWidthThen K) x cap i b t ↔
        bankNumbers ws initW=tableBitWidth (bankNumbers ws initN) ∧ BankAccepts K x cap i b u) := by
  let cap := b+1+128*ws.length
  let A := sourceCanonicalWidth
  let C := bankPlan clearWidthPlan
  let T := bankThen C.source C.exit K
  let D := checkedSourceWidthCompare T
  obtain ⟨u,us,as,p,hA,hLenA,hLA,hRA,hWidth,hKeep,hEA,hBA⟩ :=
    source_canonical_width_first x i b t ws hl hRows hr hz hn hFit
  have hEnter := bank_then_exact A.source A.exit D x i t u p as hEA hBA
  obtain ⟨bad,v,bs,q,hB,hLB,hRB,hEq,hFlag,hEB,hBB⟩ :=
    aligned_compare_first initW widthLo x i b u us hLA hA (by rwa [hLenA])
  change (bad=false ↔ bankNumbers us initW=bankNumbers us widthLo) at hEq
  rw [hWidth,hKeep initW (by unfold SourceWidthTemp; decide)] at hEq
  rw [hLenA] at hBB hRB
  have hGuard := compiled_guarded_call_iff (alignedCompare initW widthLo) T alignedCompareExit
    (fun p => !alignedCompareBad p) (fun _ => T.initial) x hEB hBB
  have hAccept : BankAccepts D x cap i b u ↔
      bankNumbers ws initW=tableBitWidth (bankNumbers ws initN) ∧ BankAccepts T x cap i b v := by
    have he : (!alignedCompareBad q)=true ↔
      bankNumbers ws initW=tableBitWidth (bankNumbers ws initN) := by
      rw [hFlag]
      simpa using hEq
    have he' := (bounded_compile_from_iff D x cap (bankAt D.initial i b u)).symm.trans hGuard
    simpa only [he,BankAccepts,bankAt] using he'
  have hSafe : bankPlanSafe us.length clearWidthPlan (bankNumbers us) := by
    simp [clearWidthPlan,bankPlanSafe,BankInstruction.safe]
  obtain ⟨z,zs,cs,s,hC,hLenC,hLC,hRC,hNumC,hEC,hBC⟩ :=
    bank_plan_first clearWidthPlan x i b v us hLB hB (by rwa [hLenA]) hSafe
  rw [hLenA] at hRC hBC
  have hClean := bank_then_exact C.source C.exit K x i v z s cs hEC hBC
  have hZeroU := (hKeep initZero (by unfold SourceWidthTemp; decide)).trans hz
  have hVals (k : Fin 128) :
      bankNumbers zs k=if WidthTemporary k then 0 else bankNumbers us k := by
    rw [hNumC,clear_width_effect _ hZeroU]
  refine ⟨z,zs,hC,hLenC.trans hLenA,hLC,hRC,?_,?_,
    hEnter.trans (hAccept.trans (and_congr Iff.rfl hClean))⟩
  · intro k hk
    rw [hVals,if_pos hk]
  · intro k hk hU
    rw [hVals,if_neg hk]
    apply hKeep
    rintro (h1|h2|h3|h4|h5)
    · exact hU h1
    · exact hk (.inl h2)
    · exact hk (.inr (.inl h3))
    · exact hk (.inr (.inr (.inr (.inl h4))))
    · exact hk (.inr (.inr (.inr (.inr h5))))

end P13.Diagnostics.Indexed.PhysicalAdapter
