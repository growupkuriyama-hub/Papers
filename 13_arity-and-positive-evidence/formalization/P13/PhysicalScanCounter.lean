import P13.PhysicalRankKind

/-! Arm one descending scan iteration on the physical bank. From
the left delimiter, consume one from the stored remaining count
and return to that delimiter. Unsigned underflow is distinguished
from a valid zero-based letter index. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

abbrev ScanArmSize (C : ℕ) := 2+Wide.size C

def scanArm {C : ℕ} (zero remaining : Fin C) : Source (ScanArmSize C) 1 :=
  link (fixedAdvance 1) (program .subtract zero remaining true) advanceExit
    (fun _ => (program (c:=1) .subtract zero remaining true).initial)

def armExit {C : ℕ} : Fin (ScanArmSize C)→Bool := secondExit exit

def armReady {C : ℕ} : Fin (ScanArmSize C)→Bool :=
  secondExit (fun p => doneFlag p==some false)

def armEmpty {C : ℕ} : Fin (ScanArmSize C)→Bool :=
  secondExit (fun p => doneFlag p==some true)

def armStart {C n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) : Config (ScanArmSize C) n :=
  mapConfig leftPC (advanceAt 0 i b t)

def armEnd {C n : ℕ} (empty : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) : Config (ScanArmSize C) n :=
  mapConfig rightPC (Wide.active (done empty) i b t)

theorem arm_exit_split {C : ℕ} (p : Fin (ScanArmSize C)) :
    armExit p=(armReady p || armEmpty p) := by
  unfold armExit armReady armEmpty secondExit
  cases h : (finSumFinEquiv (m:=2) (n:=Wide.size C)).symm p with
  | inl u => simp [h]
  | inr k =>
    simp only [h,exit]
    cases hk : doneFlag k with
    | none => rfl
    | some f => cases f <;> rfl

theorem arm_outcome_flag {C n : ℕ} (empty : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    atExit (armReady (C:=C)) (armEnd empty i b t)= !empty ∧
      atExit (armEmpty (C:=C)) (armEnd empty i b t)=empty := by
  unfold armReady armEmpty armEnd
  rw [exit_right_exact,exit_right_exact]
  change ((doneFlag ((Wide.codec C).symm (done empty))==some false)= !empty) ∧
    ((doneFlag ((Wide.codec C).symm (done empty))==some true)=empty)
  rw [flag_done]
  cases empty <;> decide

theorem scan_arm_first {C n : ℕ} (zero remaining : Fin C) (x : Fin n→Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZ : value (column zero ws)=0)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let before := value (column remaining ws)
    let z := decide (before=0)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)),
      as.length≤4*(C*ws.length)+4 ∧
      BoundedTrace (scanArm zero remaining) x (b+1+C*ws.length) (armStart (C:=C) i b t) as ∧
      FirstExit (scanArm zero remaining) x armExit (armStart (C:=C) i b t) as (armEnd (C:=C) z i b u) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      (0<before→value (column remaining out)=before-1) ∧
      (∀ p,p≠remaining→column p out=column p ws) ∧
      u b=marker ∧ u (b+1+C*ws.length)=marker := by
  let D := evaluate .subtract zero remaining true ws
  have hF : D.1=decide (value (column remaining ws)=0) := by
    have hE := bank_borrow_iff zero remaining ws hZ
    by_cases hz : value (column remaining ws)=0
    · rw [hE.mpr hz]; simp [hz]
    · cases hd : D.1 with
      | false => simp [hz]
      | true => exact (hz (hE.mp hd)).elim
  have hRes (h : 0<value (column remaining ws)) : value (column remaining D.2)=value (column remaining ws)-1 := by
    have he := subtract_value zero remaining true ws
    change value (column remaining D.2)+value (column zero ws)+Register.bit true=
      value (column remaining ws)+2^ws.length*Register.bit D.1 at he
    rw [hF,show (decide (value (column remaining ws)=0) : Bool)=false from decide_eq_false (by omega),hZ] at he
    simp [Register.bit] at he
    dsimp only [D] at he ⊢
    omega
  obtain ⟨as,u,hA,hAE,hAS,hR,hFrame⟩ :=
    bank_first_exit .subtract zero remaining true (0 : Fin 1) x i b t ws hl hw hr
  change FirstExit _ _ _ _ as (Wide.active (done D.1) i b u) at hAE
  rw [hF] at hAE
  obtain ⟨hMove,hMoveS⟩ := fixed_advance_replay x i b 1 t (0 : Fin 2) rfl
  let up := fun (_ : Fin 2) => (program (c:=1) .subtract zero remaining true).initial
  have hUp : resumeConfig up (advanceAt (Fin.last 1) i (b+1) t)=
      Wide.active (ready zero true) i (b+1) t := rfl
  obtain ⟨hAll,_⟩ := hMove.chain_bounded (fixedAdvance 1) (program .subtract zero remaining true)
    advanceExit up x (0 : Fin 1) (hMoveS.mono (l:=b+1+C*ws.length) (by omega)) (hUp.symm ▸ hAS)
  have hE := linked_first_exit (fixedAdvance 1) (program .subtract zero remaining true) advanceExit
    exit up x (0 : Fin 1) hMove (hUp.symm ▸ hAE)
  refine ⟨0::0::as, u,D.2,?_,hAll,hE,hR,eval_length ..,hRes,
    (fun p hp => other_column .subtract zero remaining p true ws hp),
    (hFrame b (.inl le_rfl)).trans hl,(hFrame _ (.inr (by omega))).trans hr⟩
  simp only [List.length_cons]
  omega

end P13.Diagnostics.Indexed.PhysicalAdapter
