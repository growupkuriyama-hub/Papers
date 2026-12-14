import P13.PhysicalCounting.OracleWalkReports

/-! Exact physical counter and copy primitives for the ordinal survey.
The command reports its carry/borrow, exact payload rows, and untouched
columns at the first return. It works for any prepared bank width. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

theorem arithmetic_returned {C : ℕ} (op : Wide.Command C) (f : Bool) :
    (arithmeticBlock op).returned ((Wide.codec C).symm (Wide.done f))=some (flagLabel f) := by
  change (Wide.doneFlag ((Wide.codec C).symm (Wide.done f))).map flagLabel=_
  rw [Wide.flag_done]
  rfl

theorem arithmetic_exit {C : ℕ} (op : Wide.Command C) : (arithmeticBlock op).exit=Wide.exit := by
  funext p
  change ((Wide.doneFlag p).map flagLabel).isSome = (Wide.doneFlag p).isSome
  cases Wide.doneFlag p <;> rfl

theorem arithmetic_blind {C n : ℕ} (op : Wide.Command C) (x : Fin n→Bool)
    (p : Config (arithmeticBlock op).controls n) (a d : Fin 2) :
    TwoTrack.step (arithmeticBlock op).source x p a=TwoTrack.step (arithmeticBlock op).source x p d := by
  rcases p with _|(_|⟨_,_,_,_⟩) <;> rfl

theorem arithmetic_bank_report {C n : ℕ} (op : Wide.Command C) (x : Fin n→Bool)
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hL : t b=marker) (hR : Rows t (b+1) ws) (hEnd : t (b+1+C*ws.length)=marker) :
    let q := evaluate op.mode op.src op.dst op.flag ws
    ∃ u, Block.Report (arithmeticBlock op) x (b+1+C*ws.length) b t
       (flagLabel q.1) b u (4*(C*ws.length)+3) ∧
      Rows u (b+1) q.2 ∧ u b=marker ∧ u (b+1+C*ws.length)=marker := by
  obtain ⟨trace,u,hT,hE,hB,hRows,hFrame⟩ :=
    bank_first_exit op.mode op.src op.dst op.flag (0 : Fin 2) x 0 b t ws hL hR hEnd
  refine ⟨u,⟨_,trace,?_,hB,arithmetic_returned op _,by omega⟩,hRows,?_,?_⟩
  · rw [arithmetic_exit]
    exact hE
  · exact (hFrame b (.inl le_rfl)).trans hL
  · exact (hFrame _ (.inr (by omega))).trans hEnd

def increaseCommand {C : ℕ} (zero counter : Fin C) : Wide.Command C :=
  ⟨.add,zero,counter,true⟩

def decreaseCommand {C : ℕ} (zero counter : Fin C) : Wide.Command C :=
  ⟨.subtract,zero,counter,true⟩

theorem survey_increase_exact {C : ℕ} (zero counter : Fin C) (ws : List (Row C))
    (hZero : value (column zero ws)=0) (hFit : value (column counter ws)+1<2^ws.length) :
    let out := evaluate .add zero counter true ws
    out.1=false ∧ value (column counter out.2)=value (column counter ws)+1 := by
  let out := evaluate .add zero counter true ws
  have h := add_value zero counter true ws
  change value (column counter out.2)+2^ws.length*Register.bit out.1=
    value (column counter ws)+value (column zero ws)+Register.bit true at h
  rw [hZero] at h
  cases hh : out.1 with
  | false =>
    simp only [hh,Register.bit,if_true,Bool.false_eq_true,if_false,Nat.mul_zero,Nat.add_zero] at h
    exact ⟨hh,h⟩
  | true =>
    simp only [hh,Register.bit,if_true,Nat.mul_one,Nat.add_zero] at h
    omega

theorem survey_decrease_exact {C : ℕ} (zero counter : Fin C) (ws : List (Row C))
    (hZero : value (column zero ws)=0) (hPos : 0<value (column counter ws)) :
    let out := evaluate .subtract zero counter true ws
    out.1=false ∧ value (column counter out.2)+1=value (column counter ws) := by
  let out := evaluate .subtract zero counter true ws
  have h := subtract_value zero counter true ws
  have hBorrow := bank_borrow_iff zero counter ws hZero
  have hf : out.1=false := by
    cases hFlag : out.1
    · rfl
    · exact (Nat.ne_of_gt hPos (hBorrow.mp hFlag)).elim
  change value (column counter out.2)+value (column zero ws)+Register.bit true=
    value (column counter ws)+2^ws.length*Register.bit out.1 at h
  rw [hZero,hf] at h
  simp only [Register.bit,if_true,Bool.false_eq_true,if_false,Nat.mul_zero,Nat.add_zero] at h
  exact ⟨hf,h⟩

theorem survey_increment_report {C n : ℕ} (zero counter : Fin C) (x : Fin n→Bool)
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZero : value (column zero ws)=0) (hFit : value (column counter ws)+1<2^ws.length)
    (hL : t b=marker) (hR : Rows t (b+1) ws) (hEnd : t (b+1+C*ws.length)=marker) :
    ∃ u out, Block.Report (arithmeticBlock (increaseCommand zero counter)) x
        (b+1+C*ws.length) b t 0 b u (4*(C*ws.length)+3) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column counter out)=value (column counter ws)+1 ∧
      (∀ k,k≠counter→column k out=column k ws) ∧ u b=marker ∧ u (b+1+C*ws.length)=marker := by
  obtain ⟨u,hRep,hRows,hLeft,hRight⟩ :=
    arithmetic_bank_report (increaseCommand zero counter) x b t ws hL hR hEnd
  obtain ⟨hFlag,hVal⟩ := survey_increase_exact zero counter ws hZero hFit
  change Block.Report _ _ _ _ t (flagLabel (evaluate .add zero counter true ws).1) b u _ at hRep
  rw [hFlag] at hRep
  exact ⟨u,_,hRep,hRows,eval_length ..,hVal,(fun k hk => other_column .add zero counter k true ws hk), hLeft,hRight⟩

theorem survey_decrement_report {C n : ℕ} (zero counter : Fin C) (x : Fin n→Bool)
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZero : value (column zero ws)=0) (hPos : 0<value (column counter ws))
    (hL : t b=marker) (hR : Rows t (b+1) ws) (hEnd : t (b+1+C*ws.length)=marker) :
    ∃ u out, Block.Report (arithmeticBlock (decreaseCommand zero counter)) x
        (b+1+C*ws.length) b t 0 b u (4*(C*ws.length)+3) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column counter out)+1=value (column counter ws) ∧
      (∀ k,k≠counter→column k out=column k ws) ∧ u b=marker ∧ u (b+1+C*ws.length)=marker := by
  obtain ⟨u,hRep,hRows,hLeft,hRight⟩ :=
    arithmetic_bank_report (decreaseCommand zero counter) x b t ws hL hR hEnd
  obtain ⟨hFlag,hVal⟩ := survey_decrease_exact zero counter ws hZero hPos
  change Block.Report _ _ _ _ t (flagLabel (evaluate .subtract zero counter true ws).1) b u _ at hRep
  rw [hFlag] at hRep
  exact ⟨u,_,hRep,hRows,eval_length ..,hVal,(fun k hk => other_column .subtract zero counter k true ws hk), hLeft,hRight⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
