import P13.PhysicalTableRead.TwoTrackDriverFirstExit
import P13.PhysicalTableRead.TwoTrackWideSeek

/-! Physical repeated addition, with an explicit command loop. This
computes the main mixed-radix part of a table address without a
built-in multiplication instruction. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker value)

def multiplyAdd {C : ℕ} (zero counter addend acc : Fin C) : Driver C 3 1 where
  entry := 0
  cmd p :=
    if p=0 then ⟨.subtract,zero,counter,true⟩
    else if p=1 then ⟨.add,addend,acc,false⟩ else ⟨.copy,zero,zero,false⟩
  branch p f _ _ :=
    if p=0 then .next (if f then 2 else 1) .stay
    else if p=1 then .next 0 .stay else .accept

private theorem decrement_column {C : ℕ} (zero counter : Fin C) (ws : List (Row C))
    (v : ℕ) (hz : value (column zero ws)=0) (hv : value (column counter ws)=v+1) :
    let q := evaluate .subtract zero counter true ws
    q.1=false ∧ value (column counter q.2)=v := by
  let q := evaluate .subtract zero counter true ws
  have hf : q.1=false := by
    cases he : q.1
    · rfl
    · have hh := (bank_borrow_iff zero counter ws hz).mp he
      omega
  have hh := subtract_value zero counter true ws
  change value (column counter q.2)+value (column zero ws)+Register.bit true =
    value (column counter ws)+2^ws.length*Register.bit q.1 at hh
  simp only [hv,hz,hf,Register.bit,Bool.false_eq_true,if_false,if_true,Nat.mul_zero,
    Nat.add_zero] at hh
  exact ⟨hf,by dsimp only [q] at hh ⊢; omega⟩

private theorem addition_column {C : ℕ} (addend acc : Fin C) (ws : List (Row C))
    (h : value (column acc ws)+value (column addend ws)<2^ws.length) :
    value (column acc (evaluate .add addend acc false ws).2)=
      value (column acc ws)+value (column addend ws) := by
  have he := add_value addend acc false ws
  cases hb : (evaluate .add addend acc false ws).1 <;> simp [Register.bit,hb] at he <;> omega

def multiplyDone (p : Fin 3) : Bool := decide (p=2)

theorem multiplyAdd_until {C n : ℕ} (zero counter addend acc : Fin C)
    (hzc : zero≠counter) (hza : zero≠acc) (hca : counter≠acc) (hac : addend≠counter) (haa : addend≠acc)
    (input : Fin n → Bool) (i : Fin (n+2)) (w : List (Row C)) (v : ℕ)
    (hv : value (column counter w)=v) (hz : value (column zero w)=0)
    (hfit : value (column acc w)+v*value (column addend w)<2^w.length) :
    ∃ u, Until (multiplyAdd zero counter addend acc) input multiplyDone
      ⟨0,i,w⟩ (List.replicate (2*v+1) 0) ⟨2,i,u⟩ ∧
      value (column acc u)=value (column acc w)+v*value (column addend w) ∧
      (∀ p, p≠counter → p≠acc → column p u=column p w) := by
  let D := multiplyAdd zero counter addend acc
  induction v generalizing w with
  | zero =>
    let q := evaluate .subtract zero counter true w
    have hq : q.1=true := (bank_borrow_iff zero counter w hz).mpr hv
    have ht : nextLive D input ⟨0,i,w⟩ 0=some ⟨2,i,q.2⟩ := by
      change nextLive (multiplyAdd zero counter addend acc) input ⟨0,i,w⟩ 0=_
      simp [nextLive,multiplyAdd,Command.effect,←show q = evaluate .subtract zero counter true w from rfl,hq,move]
    refine ⟨q.2,?_,?_,fun p hp _ => other_column .subtract zero counter p true w hp⟩
    · exact .more rfl ht (.done rfl)
    · rw [Nat.zero_mul,Nat.add_zero,other_column .subtract zero counter acc true w (Ne.symm hca)]
  | succ v ih =>
    let q := evaluate .subtract zero counter true w
    let z := evaluate .add addend acc false q.2
    have ⟨hf,hcount⟩ := decrement_column zero counter w v hz hv
    have hz₁ : value (column zero q.2)=0 := by
      rw [other_column .subtract zero counter zero true w hzc,hz]
    have hacc : column acc q.2=column acc w :=
      other_column .subtract zero counter acc true w (Ne.symm hca)
    have hadd : column addend q.2=column addend w :=
      other_column .subtract zero counter addend true w hac
    have hstep : nextLive D input ⟨0,i,w⟩ 0=some ⟨1,i,q.2⟩ := by
      change nextLive (multiplyAdd zero counter addend acc) input ⟨0,i,w⟩ 0=_
      simp [nextLive,multiplyAdd,Command.effect,hf,move,q]
    have hstep' : nextLive D input ⟨1,i,q.2⟩ 0=some ⟨0,i,z.2⟩ := by
      simp [nextLive,D,multiplyAdd,Command.effect,move,z]
    have hsum : value (column acc z.2)=value (column acc w)+value (column addend w) := by
      rw [←hacc,←hadd]
      apply addition_column
      rw [hacc,hadd,eval_length]
      rw [Nat.succ_mul] at hfit
      omega
    have hz₂ : value (column zero z.2)=0 := by
      rw [other_column .add addend acc zero false q.2 hza,hz₁]
    have hc₂ : value (column counter z.2)=v := by
      rw [other_column .add addend acc counter false q.2 hca,hcount]
    have ha₂ : column addend z.2=column addend w :=
      (other_column .add addend acc addend false q.2 haa).trans hadd
    have hl₂ : z.2.length=w.length := (eval_length ..).trans (eval_length ..)
    have hn : value (column acc z.2)+v*value (column addend z.2)<2^z.2.length := by
      rw [hl₂,hsum,ha₂]
      rw [Nat.succ_mul] at hfit
      omega
    obtain ⟨u,hu,hr,ho⟩ := ih z.2 hc₂ hz₂ hn
    refine ⟨u,?_,?_,?_⟩
    · rw [show 2*(v+1)+1=(2*v+1)+1+1 by omega,List.replicate_succ,List.replicate_succ]
      exact .more rfl hstep (.more rfl hstep' hu)
    · rw [hr,hsum,ha₂,Nat.succ_mul]
      omega
    · intro p hp₁ hp₂
      exact (ho p hp₁ hp₂).trans ((other_column .add addend acc p false q.2 hp₂).trans
        (other_column .subtract zero counter p true w hp₁))

theorem multiplyAdd_live {C n : ℕ} (zero counter addend acc : Fin C)
    (hzc : zero≠counter) (hza : zero≠acc) (hca : counter≠acc) (hac : addend≠counter) (haa : addend≠acc)
    (input : Fin n → Bool) (i : Fin (n+2)) (w : List (Row C)) (v : ℕ)
    (hv : value (column counter w)=v) (hz : value (column zero w)=0)
    (hfit : value (column acc w)+v*value (column addend w)<2^w.length) :
    ∃ u, LiveRun (multiplyAdd zero counter addend acc) input
      ⟨0,i,w⟩ (List.replicate (2*v+1) 0) ⟨2,i,u⟩ ∧
      value (column acc u)=value (column acc w)+v*value (column addend w) ∧
      (∀ p, p≠counter → p≠acc → column p u=column p w) := by
  obtain ⟨u,hu,hv,hp⟩ := multiplyAdd_until zero counter addend acc hzc hza hca hac haa input i w v hv hz hfit
  exact ⟨u,hu.live,hv,hp⟩

/-- A fixed physical loop reaches the explicit continuation state 2
with acc updated to acc+counter*addend. For row-major addressing use
acc=j+1, counter=i, and addend=K. The input head stays unchanged. -/
theorem compiled_multiply_add {C n : ℕ} (zero counter addend acc : Fin C)
    (hzc : zero≠counter) (hza : zero≠acc) (hca : counter≠acc) (hac : addend≠counter) (haa : addend≠acc)
    (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (tape : ℕ → Symbol) (w : List (Row C))
    (hz : value (column zero w)=0)
    (hfit : value (column acc w)+value (column counter w)*value (column addend w)<2^w.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) w) (hm : tape (b+1+C*w.length)=marker) :
    let D := multiplyAdd zero counter addend acc
    let v := value (column counter w)
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w' : List (Row C)),
      as.length≤4*((2*v+1)*(4*(C*w.length)+3)) ∧
      Within (compile (drive D)) input (2*(b+1+C*w.length)+1)
        (encode (driveStart D 0 i (b+1) tape)) as ∧
      read (unboundedStep (compile (drive D)) input)
        (encode (driveStart D 0 i (b+1) tape)) as=
          encode (driveStart D 2 i (b+1) u) ∧
      Rows u (b+1) w' ∧ w'.length=w.length ∧
      value (column acc w')=value (column acc w)+v*value (column addend w) ∧
      (∀ p, p≠counter → p≠acc → column p w'=column p w) ∧
      (∀ x, x≤b ∨ b+C*w.length<x → u x=tape x) := by
  obtain ⟨w',hr,hv,hp⟩ := multiplyAdd_live zero counter addend acc hzc hza hca hac haa
    input i w _ rfl hz hfit
  obtain ⟨as,u,hf,hs,he,hu,ho⟩ := hr.compiled b tape hl hw hm
  rw [List.length_replicate] at hf
  exact ⟨as,u,w',hf,hs,he,hu,hr.width,hv,hp,ho⟩

end P11.Complexity.WorkTape.TwoTrack.Wide
