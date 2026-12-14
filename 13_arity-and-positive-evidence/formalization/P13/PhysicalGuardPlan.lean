import P13.PhysicalRegisterEqual
import P13.PhysicalTableRead.TwoTrackDriverFirstExit

/-! A finite conjunction of physical register tests. Each test can
ask for equality or disequality. The real binary-tape routine stops
at the first mismatch, preserves all registers, and uses constant
control independent of input size. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

abbrev RegisterTest (C : ℕ) := Fin C×Fin C×Bool

def registerTest {C : ℕ} (ws : List (Row C)) (test : RegisterTest C) : Bool :=
  decide (value (column test.1 ws)=value (column test.2.1 ws))==test.2.2

def guardDriver {C : ℕ} (zero : Fin C) (plan : List (RegisterTest C)) : Driver C (plan.length+2) 1 where
  entry := 0
  cmd p :=
    match plan[p.val]? with
    | none => (⟨.copy,zero,zero,false⟩ : Command C)
    | some test => ⟨.compare,test.1,test.2.1,false⟩
  branch p f _ _ :=
    if h : p.val<plan.length then
      if (!f)==(plan[p.val].2.2) then Jump.next (K:=plan.length+2) ⟨p.val+1,by omega⟩ .stay
      else Jump.next (Fin.last (plan.length+1)) .stay
    else Jump.accept (K:=plan.length+2)

def guardDone {C : ℕ} (plan : List (RegisterTest C)) (p : Fin (plan.length+2)) : Bool :=
  plan.length≤p.val

def guardReturn {C : ℕ} (plan : List (RegisterTest C)) (ok : Bool) : Fin (plan.length+2) :=
  if ok then ⟨plan.length,by omega⟩ else Fin.last (plan.length+1)

theorem guard_done_exact {C : ℕ} (plan : List (RegisterTest C)) (ok : Bool) :
    guardDone plan (guardReturn plan ok)=true := by
  cases ok <;> simp [guardDone,guardReturn]

theorem guard_ok_exact {C : ℕ} (plan : List (RegisterTest C)) (ok : Bool) :
    (decide ((guardReturn plan ok).val=plan.length) : Bool)=ok := by
  cases ok <;> simp [guardReturn]

theorem guard_until {C n : ℕ} (zero : Fin C) (plan : List (RegisterTest C))
    (x : Fin n→Bool) (i : Fin (n+2)) (ws : List (Row C)) (p : Fin (plan.length+2)) (hp : p.val≤plan.length) :
    let q := guardReturn plan ((plan.drop p.val).all (registerTest ws))
    ∃ as : List (Fin 1), as.length≤plan.length-p.val ∧
      Until (guardDriver zero plan) x (guardDone plan) ⟨p,i,ws⟩ as ⟨q,i,ws⟩ := by
  generalize hF : plan.length-p.val=fuel
  induction fuel generalizing p with
  | zero =>
    have he : p.val=plan.length := by omega
    have hq : p=guardReturn plan true := Fin.ext he
    rw [he,List.drop_length,List.all_nil,←hq]
    exact ⟨[],by simp,.done (by simp [guardDone,he])⟩
  | succ r ih =>
    have hlt : p.val<plan.length := by omega
    let test := plan[p.val]
    have ht : plan[p.val]?=some test := List.getElem?_eq_getElem hlt
    let res := evaluate .compare test.1 test.2.1 false ws
    have hRows : res.2=ws := compare_rows_exact ..
    have hF' : ((!res.1) == test.2.2)=registerTest ws test := by
      rw [show res.1=decide (value (column test.1 ws)≠value (column test.2.1 ws)) from compare_numeric_flag ..]
      unfold registerTest
      by_cases h' : value (column test.1 ws)=value (column test.2.1 ws) <;> simp [h']
    have hOpen : guardDone plan p=false := by simp [guardDone,Nat.not_le_of_lt hlt]
    have hDrop : plan.drop p.val=test::plan.drop (p.val+1) := by exact List.drop_eq_getElem_cons hlt
    rw [hDrop,List.all_cons]
    let next : Fin (plan.length+2) := ⟨p.val+1,by omega⟩
    have hh : nextLive (guardDriver zero plan) x ⟨p,i,ws⟩ 0=
        some ⟨if registerTest ws test then next else guardReturn plan false,i,ws⟩ := by
      have hc : (guardDriver zero plan).cmd p=⟨.compare,test.1,test.2.1,false⟩ := by
        change (match plan[p.val]? with
          | none => (⟨.copy,zero,zero,false⟩ : Command C)
          | some k => (⟨.compare,k.1,k.2.1,false⟩ : Command C))=_
        rw [ht]
      have hb : (guardDriver zero plan).branch p res.1 (readInput x i) 0 =
          .next (if registerTest ws test then next else guardReturn plan false) .stay := by
        change (if h : p.val<plan.length then
          if (!res.1)==plan[p.val].2.2 then Jump.next (K:=plan.length+2) ⟨p.val+1,by omega⟩ .stay
          else Jump.next (Fin.last (plan.length+1)) .stay else Jump.accept (K:=plan.length+2))=_
        rw [dif_pos hlt]
        change (if (!res.1)==test.2.2 then Jump.next next .stay
          else Jump.next (Fin.last (plan.length+1)) .stay)=_
        rw [hF']
        cases registerTest ws test <;> rfl
      simp only [nextLive,Snapshot.pc,Snapshot.rows,Snapshot.inputHead,hc,Command.effect]
      rw [show evaluate .compare test.1 test.2.1 false ws=res from rfl,hb,hRows]
      rfl
    cases hOK : registerTest ws test with
    | false =>
      simp only [hOK,Bool.false_eq_true,if_false,if_true] at hh
      simp only [hOK,Bool.false_and]
      exact ⟨[0],by simp,.more hOpen hh (.done (guard_done_exact _ _))⟩
    | true =>
      simp only [hOK,Bool.false_eq_true,if_false,if_true] at hh
      obtain ⟨as,hA,hR⟩ := ih next (by dsimp [next]; omega) (by dsimp [next]; omega)
      simp only [hOK,Bool.true_and]
      refine ⟨0::as,by simp only [List.length_cons]; omega,.more hOpen hh ?_⟩
      exact hR

theorem guard_first {C n : ℕ} (zero : Fin C) (plan : List (RegisterTest C))
    (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let D := guardDriver zero plan
    let start := driveStart D 0 i (b+1) t
    let stop := guardReturn plan (plan.all (registerTest ws))
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol),
      as.length≤plan.length*(4*(C*ws.length)+3) ∧
      BoundedTrace (drive D) x (b+1+C*ws.length) start as ∧
      FirstExit (drive D) x (nodeExit (guardDone plan)) start as (driveStart D stop i (b+1) u) ∧
      Rows u (b+1) ws ∧ (∀ p,p≤b ∨ b+C*ws.length<p → u p=t p) := by
  obtain ⟨clock,hC,hRun⟩ := guard_until zero plan x i ws 0 (Nat.zero_le _)
  simp only [Fin.val_zero,Nat.sub_zero,List.drop_zero] at hC hRun
  obtain ⟨as,u,hT,hS,hE,hRows,hFrame⟩ := hRun.replay b t hl hw hr
  exact ⟨as,u,hT.trans (Nat.mul_le_mul_right _ hC),hS,hE,hRows,hFrame⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
