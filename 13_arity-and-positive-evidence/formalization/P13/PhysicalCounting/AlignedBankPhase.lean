import P13.PhysicalCounting.DiagnosticBankPhases
import P13.PhysicalSerial

/-! Use an existing marker-to-marker bank phase as a callable
routine at the first data cell. Both short pointer moves are
included in the same first-exit trace and space bound. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker)

def markerEntry (q : ℕ) (M : Source q 1) := link (fixedRetreat 1) M advanceExit (fun _ => M.initial)
def markerEntryExit {q : ℕ} (f : Fin q→Bool) : Fin (2+q)→Bool := secondExit f

def alignedBankPhase (B : BankPhase) : AlignedRoutine :=
  ⟨2+B.controls+2,
    link (markerEntry _ B.source) (fixedAdvance 1) (markerEntryExit B.exit) (fun _ => 0),
    secondExit (advanceExit (C:=1))⟩

theorem marker_entry_first {q n cap : ℕ} (M : Source q 1) (f : Fin q→Bool)
    (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol)
    {as : List (Fin 1)} {u : Config q n}
    (hc : b+1≤cap)
    (he : FirstExit M x f (bankAt M.initial i b t) as u)
    (hb : BoundedTrace M x cap (bankAt M.initial i b t) as) :
    FirstExit (markerEntry q M) x (markerEntryExit f)
      (alignedAt (markerEntry q M).initial i (b+1) t) ([0,0]++as) (mapConfig rightPC u) ∧
    BoundedTrace (markerEntry q M) x cap
      (alignedAt (markerEntry q M).initial i (b+1) t) ([0,0]++as) := by
  obtain ⟨hL,hLB⟩ := fixed_retreat_first x i b 1 t (0 : Fin 2) (by decide)
  have hEnter : resumeConfig (fun (_ : Fin 2) => M.initial) (advanceAt (Fin.last 1) i b t)=
      bankAt M.initial i b t := rfl
  have hE := linked_first_exit (fixedRetreat 1) M advanceExit f (fun _ => M.initial)
    x (0 : Fin 1) hL (hEnter.symm ▸ he)
  obtain ⟨hB,_⟩ := hL.chain_bounded (fixedRetreat 1) M advanceExit (fun _ => M.initial)
    x (0 : Fin 1) (hLB.mono hc) (hEnter.symm ▸ hb)
  exact ⟨hE,hB⟩

theorem aligned_bank_phase_first {B : BankPhase} {P : ℕ→BankNumbers→Prop} {F : BankNumbers→BankNumbers}
    (hB : B.Realizes P F) {n : ℕ} (x : Fin n→Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hL : t b=marker) (hData : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker)
    (hSafe : P ws.length (bankNumbers ws)) :
    ∃ u out debit, AlignedRun (alignedBankPhase B) x i (b+1) (b+1+128*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out=F (bankNumbers ws) := by
  let cap := b+1+128*ws.length
  obtain ⟨u,out,as,p,hRows,hLen,hLeft,hRight,hNums,hStop,hBound⟩ :=
    hB x i b t ws hL hData hR hSafe
  have hc : b+1≤cap := by dsimp [cap]; omega
  obtain ⟨hA,hAB⟩ := marker_entry_first B.source B.exit x i b t hc hStop hBound
  obtain ⟨hR,hRB⟩ := fixed_advance_replay (C:=1) x i b 1 u (0 : Fin 2) (by decide)
  let M := markerEntry _ B.source
  have hLeave : resumeConfig (fun (_ : Fin (2+B.controls)) => (0 : Fin 2))
      (mapConfig (rightPC (q:=2)) (bankAt p i b u))=advanceAt 0 i b u := rfl
  have hE := linked_first_exit M (fixedAdvance 1) (markerEntryExit B.exit) advanceExit
    (fun _ => 0) x (0 : Fin 1) hA (hLeave.symm ▸ hR)
  obtain ⟨hAllB,_⟩ := hA.chain_bounded M (fixedAdvance 1) (markerEntryExit B.exit)
    (fun _ => 0) x (0 : Fin 1) hAB (hLeave.symm ▸ hRB.mono hc)
  refine ⟨u,out,as.length+4,⟨⟨rightPC (Fin.last 1),([0,0]++as)++[0,0],?_,hAllB,hE⟩⟩,
    hRows,hLen,hLeft,hRight,hNums⟩
  simp only [List.length_append,List.length_cons,List.length_nil]; omega

end P13.Diagnostics.Indexed.PhysicalAdapter
