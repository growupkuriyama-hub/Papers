import P13.PhysicalCounting.DiagnosticBlankWorkspace
import P13.PhysicalCounting.SurveyArithmetic

/-! The physical atom of footer decoding. Move left exactly one
input cell and branch on its data bit, with no change to the work
head or tape. A successful one-bit branch can then increment an
aligned bank register without moving the input head again. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

def readLeftCell : Source 4 1 where
  initial := 0
  action p s v _ :=
    if p=0 then .next 1 v .left .stay
    else if p=1 then
      match s with
      | .bit b => .next (if b then 2 else 3) v .stay .stay
      | _ => .reject
    else .next p v .stay .stay

def leftCellOne (p : Fin 4) : Bool := p=2
def leftCellZero (p : Fin 4) : Bool := p=3
def leftCellExit (p : Fin 4) : Bool := leftCellOne p || leftCellZero p

theorem actual_left_bit {N : ℕ} (x : Fin N→Bool) (j : ℕ) (hj : j+1<N+2)
    (w : ℕ) (t : ℕ→Symbol) (bit : Bool)
    (hr : readInput x (⟨j,by omega⟩ : Fin (N+2))=.bit bit) :
    let startI : Fin (N+2) := ⟨j+1,hj⟩
    let endI : Fin (N+2) := ⟨j,by omega⟩
    let dest : Fin 4 := if bit then 2 else 3
    FirstExit readLeftCell x leftCellExit (bankAt 0 startI w t) [0,0] (bankAt dest endI w t) ∧
      BoundedTrace readLeftCell x w (bankAt 0 startI w t) [0,0] := by
  let i₁ : Fin (N+2) := ⟨j+1,hj⟩
  let i₂ : Fin (N+2) := ⟨j,by omega⟩
  have hm : move .left i₁=some i₂ := by simp [move,i₁,i₂]
  have hS : TwoTrack.step readLeftCell x (bankAt 0 i₁ w t) 0=bankAt 1 i₂ w t := by
    simp [TwoTrack.step,readLeftCell,bankAt,hm,moveNat,Counter.put_same]
  have hR : TwoTrack.step readLeftCell x (bankAt 1 i₂ w t) 0=
    bankAt (if bit then 2 else 3) i₂ w t := by
    have h : readInput x i₂=.bit bit := hr
    simp [TwoTrack.step,readLeftCell,bankAt,h,move,moveNat,Counter.put_same]
  refine ⟨.more rfl ?_,.cons le_rfl ?_⟩
  · rw [hS]
    refine .more rfl ?_
    rw [hR]
    exact .done (by cases bit <;> rfl)
  · rw [hS]
    refine .cons le_rfl ?_
    rw [hR]
    exact .nil le_rfl

def footerIncrement {C : ℕ} (zero dst : Fin C) :=
  link (fixedAdvance 1) (Wide.program (c:=1) .add zero dst true)
    advanceExit (fun _ => (Wide.program (c:=1) .add zero dst true).initial)

theorem footer_increment_first {C N : ℕ} (zero dst : Fin C) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hL : t b=marker) (hR : Rows t (b+1) ws) (hEnd : t (b+1+C*ws.length)=marker)
    (hZ : value (column zero ws)=0) (hFit : value (column dst ws)+1<2^ws.length) :
    let top := b+1+C*ws.length
    ∃ (u : ℕ→Symbol) (zs : List (Row C)) (as : List (Fin 1)),
      as.length≤4*(C*ws.length)+4 ∧ Rows u (b+1) zs ∧ zs.length=ws.length ∧
      u b=marker ∧ u top=marker ∧ value (column dst zs)=value (column dst ws)+1 ∧
      (∀ c : Fin C,c≠dst→column c zs=column c ws) ∧
      FirstExit (footerIncrement zero dst) x (secondExit (Wide.exit (C:=C)))
        (bankAt (footerIncrement zero dst).initial i b t) as
        (mapConfig rightPC (Wide.active (Wide.done false) i b u)) ∧
      BoundedTrace (footerIncrement zero dst) x top (bankAt (footerIncrement zero dst).initial i b t) as := by
  let P := Wide.program (c:=1) .add zero dst true
  let f := fun (_ : Fin 2) => P.initial
  let top := b+1+C*ws.length
  obtain ⟨hMove,hMoveB⟩ := fixed_advance_replay x i b 1 t (0 : Fin 2) rfl
  obtain ⟨bs,u,hT,hE,hB,hRows,hKeep⟩ :=
    bank_first_exit .add zero dst true (0 : Fin 1) x i b t ws hL hR hEnd
  obtain ⟨hFlag,hNum⟩ := survey_increase_exact zero dst ws hZ hFit
  rw [hFlag] at hE
  have hEntry : resumeConfig f (advanceAt (Fin.last 1) i (b+1) t)=Wide.active (Wide.ready zero true) i (b+1) t := rfl
  have hExit := linked_first_exit (fixedAdvance 1) P advanceExit (Wide.exit (C:=C)) f x
    (0 : Fin 1) hMove (hEntry.symm ▸ hE)
  obtain ⟨hTrace,_⟩ := hMove.chain_bounded (fixedAdvance 1) P advanceExit f x
    (0 : Fin 1) (hMoveB.mono (Nat.le_add_right ..)) (hEntry.symm ▸ hB)
  refine ⟨u,_,_,?_,hRows,eval_length ..,(hKeep b (.inl le_rfl)).trans hL,
    (hKeep top (.inr (by dsimp [top]; omega))).trans hEnd,hNum,?_,hExit,hTrace⟩
  · simp only [List.length_append,List.length_replicate,List.length_cons]
    omega
  · exact fun c hc => other_column .add zero dst c true ws hc

end P13.Diagnostics.Indexed.PhysicalAdapter
