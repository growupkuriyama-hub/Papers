import P13.PhysicalTableRead.TwoTrackWideExit
import P13.PhysicalInputRead.TwoTrackInputSeek

/-! Physical input access driven by one column of the bank.
Subtracting zero with incoming borrow decreases the address register
once per input-head move. A separate zero column is unchanged. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker value)

def seek {C : ℕ} (zero addr : Fin C) : Source (size C+4) 1 where
  initial := leftPC (program (c:=1) .subtract zero addr true).initial
  action s x b a :=
    match finSumFinEquiv.symm s with
    | .inl p =>
      match doneFlag (C:=C) p with
      | some true => .next (rightPC (Counter.symbolPC x)) b .stay .stay
      | some false => .next (leftPC (program (c:=1) .subtract zero addr true).initial) b .right .right
      | none => mapOp leftPC ((program .subtract zero addr true).action p x b a)
    | .inr p => .next (rightPC p) b .stay .stay

def seekStart {C n : ℕ} (zero : Fin C) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) :
    Config (size C+4) n := mapConfig leftPC (active (ready zero true) i j t)

def observed {C n : ℕ} (x : InputSymbol) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config (size C+4) n := some (some (rightPC (Counter.symbolPC x),i,b,t))

/-- See an addressed end marker, but reject an address past the end. -/
def result {C n : ℕ} (input : Fin n → Bool) (i : Fin (n+2)) (v b : ℕ) (t : ℕ → Symbol) :
    Config (size C+4) n :=
  if h : i.val+v<n+2 then
    let k : Fin (n+2) := ⟨i.val+v,h⟩
    observed (C:=C) (readInput input k) k b t
  else some none

private theorem before_step {C n : ℕ} (zero addr : Fin C) (input : Fin n → Bool)
    (p : Config (size C) n) (a : Fin 1) (hp : atExit (exit (C:=C)) p=false) :
    step (seek zero addr) input (mapConfig leftPC p) a =
      mapConfig leftPC (step (program .subtract zero addr true) input p a) := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩)
  · rfl
  · rfl
  have hh : doneFlag (C:=C) s=none := by
    change (doneFlag (C:=C) s).isSome=false at hp
    cases h : doneFlag (C:=C) s <;> simp [h] at hp ⊢
  simp only [step,mapConfig,seek,leftPC,Equiv.symm_apply_apply,hh]
  cases (program .subtract zero addr true).action s (readInput input i) (t j) a with
  | accept => rfl
  | reject => rfl
  | next s b di dj =>
    cases hi : move di i <;> cases hj : moveNat dj j <;> simp [hi,hj,mapOp,leftPC]

private theorem macro_trace {C n k : ℕ} (zero addr : Fin C) (input : Fin n → Bool)
    {s t : Config (size C) n} {as : List (Fin 1)}
    (h : FirstExit (program .subtract zero addr true) input (exit (C:=C)) s as t)
    (hb : BoundedTrace (program .subtract zero addr true) input k s as) :
    read (step (seek zero addr) input) (mapConfig leftPC s) as=mapConfig leftPC t ∧
      BoundedTrace (seek zero addr) input k (mapConfig leftPC s) as := by
  induction h with
  | done _ => exact ⟨rfl,.nil (by simpa using hb.initial_head_le)⟩
  | @more p a w u hp _ ih =>
    cases hb with
    | cons hhead hs =>
      obtain ⟨he,ht⟩ := ih hs
      have hstep := before_step zero addr input p a hp
      refine ⟨?_,.cons (by simpa using hhead) ?_⟩
      · rw [read_cons,hstep,he]
      · rwa [hstep]

private theorem stop_read {C n : ℕ} (zero addr : Fin C) (input : Fin n → Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    step (seek zero addr) input (mapConfig leftPC (active (done true) i b t)) 0 =
      observed (C:=C) (readInput input i) i b t := by
  simp [step,seek,mapConfig,active,leftPC,move,moveNat,Counter.put_same,observed]

private theorem move_read {C n : ℕ} (zero addr : Fin C) (input : Fin n → Bool)
    (i i' : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (hi : move .right i=some i') :
    step (seek zero addr) input (mapConfig leftPC (active (done false) i b t)) 0 =
      seekStart zero i' (b+1) t := by
  simp [step,seek,seekStart,mapConfig,active,leftPC,program,hi,moveNat,Counter.put_same]

private theorem move_reject {C n : ℕ} (zero addr : Fin C) (input : Fin n → Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (hi : move .right i=none) :
    step (seek zero addr) input (mapConfig leftPC (active (done false) i b t)) 0=some none := by
  simp [step,seek,mapConfig,active,leftPC,hi,moveNat]

theorem bank_borrow_iff {C : ℕ} (zero addr : Fin C) (ws : List (Row C))
    (hz : value (column zero ws)=0) :
    (evaluate .subtract zero addr true ws).1=true ↔ value (column addr ws)=0 := by
  rw [eval_flag,Register.subtract_borrow_iff,left_pair,right_pair,hz]
  simp [Register.bit]

theorem bank_seek_replay {C n : ℕ} (zero addr : Fin C) (hne : zero≠addr) (input : Fin n → Bool)
    (v : ℕ) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C))
    (hv : value (column addr ws)=v) (hz : value (column zero ws)=0)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker) :
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (ws' : List (Row C)),
      as.length≤(v+1)*(4*(C*ws.length)+3) ∧
      BoundedTrace (seek zero addr) input (b+1+C*ws.length) (seekStart zero i (b+1) t) as ∧
      read (step (seek zero addr) input) (seekStart zero i (b+1) t) as=result input i v b u ∧
      Rows u (b+1) ws' ∧ ws'.length=ws.length ∧ (∀ p, p≠addr → column p ws'=column p ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) := by
  induction v generalizing i t ws with
  | zero =>
    let q := evaluate .subtract zero addr true ws
    have he : q.1=true := (bank_borrow_iff zero addr ws hz).mpr hv
    obtain ⟨as,u,ha,ht,hs,hu,ho⟩ := bank_first_exit .subtract zero addr true (0 : Fin 1)
      input i b t ws hl hw hm
    obtain ⟨hr,hb⟩ := macro_trace zero addr input ht hs
    change _ = mapConfig leftPC (active (done q.1) i b u) at hr
    rw [he] at hr
    change BoundedTrace (seek zero addr) input _ (seekStart zero i (b+1) t) as at hb
    change read (step (seek zero addr) input) (seekStart zero i (b+1) t) as=_ at hr
    refine ⟨as++[0],u,q.2,?_,?_,?_,hu,eval_length ..,
      fun p hp => other_column .subtract zero addr p true ws hp,ho⟩
    · simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul]
      omega
    · apply hb.append
      rw [hr]
      apply BoundedTrace.cons (by change b≤_; omega)
      rw [stop_read]
      exact .nil (by change b≤_; omega)
    · rw [read_append,hr,read_cons,stop_read,read_nil]
      have hi := i.isLt
      simp only [result,Nat.add_zero,dif_pos hi]
  | succ v ih =>
    let q := evaluate .subtract zero addr true ws
    have hf : q.1=false := by
      cases hq : q.1
      · rfl
      · have hh := (bank_borrow_iff zero addr ws hz).mp hq
        omega
    have hn : value (column addr q.2)=v := by
      have hh := subtract_value zero addr true ws
      change value (column addr q.2)+value (column zero ws)+Register.bit true =
        value (column addr ws)+2^ws.length*Register.bit q.1 at hh
      simp only [hv,hz,hf,Register.bit,Bool.false_eq_true,if_false,if_true,Nat.mul_zero,
        Nat.add_zero] at hh
      omega
    have hz' : value (column zero q.2)=0 := by
      rw [other_column .subtract zero addr zero true ws hne,hz]
    obtain ⟨as,u,ha,ht,hs,hu,ho⟩ := bank_first_exit .subtract zero addr true (0 : Fin 1)
      input i b t ws hl hw hm
    obtain ⟨hread,htrace⟩ := macro_trace zero addr input ht hs
    change _ = mapConfig leftPC (active (done q.1) i b u) at hread
    rw [hf] at hread
    change BoundedTrace (seek zero addr) input _ (seekStart zero i (b+1) t) as at htrace
    change read (step (seek zero addr) input) (seekStart zero i (b+1) t) as=_ at hread
    have hlen : q.2.length=ws.length := eval_length ..
    by_cases hi : i.val+1<n+2
    · let i' : Fin (n+2) := ⟨i.val+1,hi⟩
      have hmove : move .right i=some i' := by simp [move,hi,i']
      have hl' := (ho b (.inl le_rfl)).trans hl
      have hm' : u (b+1+C*q.2.length)=marker := by
        rw [hlen,ho _ (.inr (by omega)),hm]
      obtain ⟨cs,p,rs,hc,hcspace,hcread,hrows,hrowslen,hother,hframe⟩ :=
        ih i' u q.2 hn hz' hl' hu hm'
      rw [hlen] at hc hcspace hrowslen
      refine ⟨as++0::cs,p,rs,?_,?_,?_,hrows,hrowslen,?_,?_⟩
      · simp only [List.length_append,List.length_cons]
        have hh : as.length+1≤4*(C*ws.length)+3 := by omega
        calc
          as.length+(cs.length+1) = (as.length+1)+cs.length := by omega
          _ ≤ (4*(C*ws.length)+3)+(v+1)*(4*(C*ws.length)+3) := Nat.add_le_add hh hc
          _ = _ := by ring
      · apply htrace.append
        rw [hread]
        apply BoundedTrace.cons (by change b≤_; omega)
        rw [move_read zero addr input i i' b u hmove]
        exact hcspace
      · rw [read_append,hread,read_cons,move_read zero addr input i i' b u hmove,hcread]
        have hpos : i'.val+v=i.val+(v+1) := by dsimp [i']; omega
        unfold result
        simp only [hpos]
      · intro j hj
        exact (hother j hj).trans (other_column .subtract zero addr j true ws hj)
      · intro p hp
        exact (hframe p (by simpa only [hlen] using hp)).trans (ho p hp)
    · have hmove : move .right i=none := by simp [move,hi]
      refine ⟨as++[0],u,q.2,?_,?_,?_,hu,hlen,
        fun p hp => other_column .subtract zero addr p true ws hp,ho⟩
      · simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
        have ht : 4*(C*ws.length)+3 ≤ (v+1+1)*(4*(C*ws.length)+3) := by
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right _ (by omega : 1≤v+1+1)
        omega
      · apply htrace.append
        rw [hread]
        apply BoundedTrace.cons (by change b≤_; omega)
        rw [move_reject zero addr input i b u hmove]
        exact .nil (Nat.zero_le _)
      · rw [read_append,hread,read_cons,move_reject zero addr input i b u hmove,read_nil]
        simp [result,show ¬i.val+(v+1)<n+2 by omega]

/-- A literal binary tape seek. One column is consumed, all other
columns are preserved, and every head position lies within the bank.
The observable result is the exact symbol or a rejecting state. -/
theorem compiled_bank_seek {C n : ℕ} (zero addr : Fin C) (hne : zero≠addr) (input : Fin n → Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0) (hl : t b=marker) (hw : Rows t (b+1) ws)
    (hm : t (b+1+C*ws.length)=marker) :
    let v := value (column addr ws)
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (ws' : List (Row C)),
      as.length≤4*((v+1)*(4*(C*ws.length)+3)) ∧
      Within (compile (seek zero addr)) input (2*(b+1+C*ws.length)+1)
        (encode (seekStart zero i (b+1) t)) as ∧
      read (unboundedStep (compile (seek zero addr)) input)
        (encode (seekStart zero i (b+1) t)) as=encode (result (C:=C) input i v b u) ∧
      Rows u (b+1) ws' ∧ ws'.length=ws.length ∧ (∀ p, p≠addr → column p ws'=column p ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) := by
  obtain ⟨as,u,ws',ha,hs,hr,hu,hlen,hc,hf⟩ := bank_seek_replay zero addr hne input _ i b t ws rfl hz hl hw hm
  refine ⟨expand as,u,ws',?_,hs.expand,?_,hu,hlen,hc,hf⟩
  · rw [Counter.expand_length]; exact Nat.mul_le_mul_left _ ha
  · rw [read_expand,hr]

end P11.Complexity.WorkTape.TwoTrack.Wide
