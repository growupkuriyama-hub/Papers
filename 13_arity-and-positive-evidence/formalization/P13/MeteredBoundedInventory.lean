import P13.BoundedWordEnumeration
import P13.MeteredObservedPool
import Mathlib.Computability.DFA

/-! Materialize a bounded-word inventory without rescanning the
exponent-vector space through an opaque finite-set operation.
The fixed recognizer is supplied as a measured one-way scan. -/
namespace P13.Collect.BoundedWordEnumeration.Metered

open P11.FixedTyping P11.WordWork P13.MeteredDependent
open P13.MCFG.TupleLearning.Candidates
variable {A : Type*} [DecidableEq A]

local instance boundedInventoryEq : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def power (w : Word A) : ℕ→Work (Word A)
  | 0 => ⟨1,1⟩
  | n+1 =>
    let q := power w n
    ⟨q.value*w,q.steps+q.value.length+2⟩

omit [DecidableEq A] in
theorem power_exact (w : Word A) (n : ℕ) : (power w n).value=w^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ]; exact congrArg (fun v => v*w) ih

omit [DecidableEq A] in
theorem power_charge (w : Word A) (n l : ℕ) (hn : n≤l) :
    (power w n).steps≤1+n*(l*w.length+2) := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    have h := ih (Nat.le_of_succ_le hn)
    have hL : (power w n).value.length≤l*w.length := by
      rw [power_exact,P11.FixedTyping.LowerCodeWords.len_pow]
      rw [Nat.mul_comm w.length n]
      exact Nat.mul_le_mul_right _ (Nat.le_of_succ_le hn)
    change (power w n).steps+(power w n).value.length+2≤_
    rw [Nat.add_mul,Nat.one_mul]
    omega

def expandWork : (bs : List (Word A))→(Fin bs.length→ℕ)→Work (Word A)
  | [],_ => ⟨1,1⟩
  | b::bs,f =>
    let w := power b (f (0 : Fin (bs.length+1)))
    let tail := expandWork bs (fun i => f i.succ)
    ⟨w.value*tail.value,w.steps+tail.steps+w.value.length+2⟩

omit [DecidableEq A] in
theorem expandWork_exact (bs : List (Word A)) (f : Fin bs.length→ℕ) :
    (expandWork bs f).value=expand bs f := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [expand_cons]
    change (power b (f (0 : Fin (bs.length+1)))).value*(expandWork bs (fun i => f i.succ)).value=_
    rw [power_exact,ih]

def blockMass (bs : List (Word A)) := (bs.map FreeMonoid.length).sum

omit [DecidableEq A] in
theorem expandWork_bounds (bs : List (Word A)) (f : Fin bs.length→ℕ) (l : ℕ) (hf : ∀ i,f i≤l) :
    (expandWork bs f).value.length≤l*blockMass bs ∧
      (expandWork bs f).steps≤1+l*(l+1)*blockMass bs+bs.length*(2*l+3) := by
  induction bs with
  | nil => simp [expandWork,blockMass]
  | cons b bs ih =>
    let w := power b (f (0 : Fin (bs.length+1)))
    let tail := expandWork bs (fun i => f i.succ)
    have hw : w.value.length≤l*b.length := by
      rw [power_exact,P11.FixedTyping.LowerCodeWords.len_pow]
      rw [Nat.mul_comm b.length]
      exact Nat.mul_le_mul_right _ (hf (0 : Fin (bs.length+1)))
    have hc := power_charge b (f (0 : Fin (bs.length+1))) l (hf (0 : Fin (bs.length+1)))
    have hc' : w.steps≤1+l*(l*b.length+2) := hc.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hf (0 : Fin (bs.length+1)))) 1)
    obtain ⟨hL,hT⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    refine ⟨?_,?_⟩
    · change (w.value*tail.value).length≤_
      rw [FreeMonoid.length_mul]
      unfold blockMass
      rw [List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add hw hL
    · change w.steps+tail.steps+w.value.length+2≤_
      change tail.steps≤_ at hT
      have hA : l*(l*b.length+2)+l*b.length=l*(l+1)*b.length+2*l := by ring
      change _≤1+l*(l+1)*(b.length+blockMass bs)+(bs.length+1)*(2*l+3)
      rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]
      omega

def keepCandidate (bs : List (Word A)) (l : ℕ)
    (recognize : Word A→Work Bool) (code : Fin bs.length→Fin (l+1)) : Work (List (Word A)) :=
  let w := expandWork bs (fun i => (code i).val)
  if w.value.length≤l then
    let h := recognize w.value
    ⟨if h.value then [w.value] else [],w.steps+w.value.length+h.steps+3⟩
  else ⟨[],w.steps+w.value.length+2⟩

def boundedList (bs : List (Word A)) (l : ℕ) (recognize : Word A→Work Bool) : Work (List (Word A)) :=
  let codes := tupleList (fun _ : Fin bs.length => List.finRange (l+1))
  let raw := P11.WordWork.flatMap (keepCandidate bs l recognize) codes.value
  let out := P13.MeteredDedup.dedup wordCmp raw.value
  ⟨out.value,codes.steps+raw.steps+out.steps+l+3⟩

theorem boundedRaw_mem (bs : List (Word A)) (l : ℕ) (rec : Word A→Work Bool) (w : Word A) :
    w∈(P11.WordWork.flatMap (keepCandidate bs l rec)
      (tupleList (fun _ : Fin bs.length => List.finRange (l+1))).value).value ↔
      w∈words bs l (fun a => (rec a).value) := by
  rw [flatMap_value,List.mem_flatMap,words_exact]
  constructor
  · rintro ⟨f,_,h⟩
    unfold keepCandidate at h
    dsimp only at h
    rw [expandWork_exact] at h
    by_cases hl : (expand bs (fun i => (f i).val)).length≤l
    · rw [if_pos hl] at h
      by_cases hc : (rec (expand bs (fun i => (f i).val))).value=true
      · simp only [hc,if_true,List.mem_singleton] at h
        exact ⟨h ▸ expand_fits bs _,h ▸ hl,h ▸ hc⟩
      · simp [hc] at h
    · simp [hl] at h
  · rintro ⟨hw,hl,hc⟩
    obtain ⟨f,hf⟩ := fits_expand_of_length hw hl
    refine ⟨f,(tupleList_mem _ _).mpr (fun _ => List.mem_finRange _),?_⟩
    unfold keepCandidate
    dsimp only
    simp [expandWork_exact,hf,hl,hc]

theorem boundedList_mem (bs : List (Word A)) (l : ℕ) (rec : Word A→Work Bool) (w : Word A) :
    w∈(boundedList bs l rec).value ↔ w∈words bs l (fun a => (rec a).value) := by
  unfold boundedList
  dsimp only
  rw [P13.MeteredDedup.mem_same _ wordCmp_exact]
  exact boundedRaw_mem bs l rec w

def expCharge (m C l N : ℕ) := 4+l*(l+1)*C+m*(2*l+3)+l*C+N

def invBudget (m C l N : ℕ) :=
  P13.MeteredDependent.debit (l+1) m+1+(l+1)^m*(expCharge m C l N+2)+
    P13.MeteredDedup.debit ((l+1)^m) (l+1)+l+3

theorem boundedList_bounds (bs : List (Word A)) (l : ℕ) (rec : Word A→Work Bool) (N : ℕ)
    (hn : ∀ w,w.length≤l → (rec w).steps≤N) :
    (boundedList bs l rec).steps≤ invBudget bs.length (blockMass bs) l N ∧
      (boundedList bs l rec).value.length≤(l+1)^bs.length := by
  let codes := tupleList (fun _ : Fin bs.length => List.finRange (l+1))
  let raw := P11.WordWork.flatMap (keepCandidate bs l rec) codes.value
  let out := P13.MeteredDedup.dedup wordCmp raw.value
  let q := (l+1)^bs.length
  let C := expCharge bs.length (blockMass bs) l N
  have hL : codes.value.length≤q := tupleList_len_le _ _ (fun _ => by simp)
  have hS : codes.steps≤P13.MeteredDependent.debit (l+1) bs.length :=
    tupleList_steps _ _ (fun _ => by simp)
  have hEach (f : Fin bs.length→Fin (l+1)) :
      (keepCandidate bs l rec f).steps≤C ∧ (keepCandidate bs l rec f).value.length≤1 := by
    obtain ⟨hl,hs⟩ := expandWork_bounds bs (fun i => (f i).val) l (fun j => Nat.le_of_lt_succ (f j).isLt)
    unfold keepCandidate
    dsimp only
    split
    · rename_i h
      have hN := hn _ h
      constructor
      · change (expandWork bs (fun i => (f i).val)).steps+(expandWork bs (fun i => (f i).val)).value.length+
          (rec (expandWork bs (fun i => (f i).val)).value).steps+3≤C
        unfold C expCharge
        omega
      · cases (rec (expandWork bs (fun i => (f i).val)).value).value <;> simp
    · constructor
      · change (expandWork bs (fun i => (f i).val)).steps+(expandWork bs (fun i => (f i).val)).value.length+2≤C
        unfold C expCharge
        omega
      · exact Nat.zero_le _
  obtain ⟨hrS,hrL⟩ := flatMap_bounds (keepCandidate bs l rec) codes.value C 1 (fun c _ => hEach c)
  rw [Nat.mul_one] at hrL
  have hRaw : raw.value.length≤q := hrL.trans hL
  have hD := P13.MeteredDedup.work_le wordCmp wordCmp_exact raw.value (l+1)
    (fun x hx y _ => by
      have h := (words_exact bs l (fun v => (rec v).value) x).mp ((boundedRaw_mem bs l rec x).mp hx)
      exact (eqWord_steps x.toList y.toList).trans (Nat.add_le_add_right h.2.1 1))
  have hDM : P13.MeteredDedup.debit raw.value.length (l+1)≤P13.MeteredDedup.debit q (l+1) := by
    unfold P13.MeteredDedup.debit
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul hRaw hRaw)) 1
  refine ⟨?_,(P13.MeteredDedup.length_le wordCmp _).trans hRaw⟩
  change codes.steps+raw.steps+out.steps+l+3≤_
  have hm := Nat.mul_le_mul_right (C+2) hL
  change raw.steps≤1+codes.value.length*(C+1+1) at hrS
  rw [show C+1+1=C+2 by omega] at hrS
  have ht := hD.trans hDM
  change out.steps≤_ at ht
  change _≤P13.MeteredDependent.debit (l+1) bs.length+1+q*(C+2)+
     P13.MeteredDedup.debit q (l+1)+l+3
  omega

section Recognizer

variable {Q : Type*} (M : DFA A Q) [DecidablePred (fun q => q∈M.accept)]

def scanDFA : Q→List A→Work Bool
  | q,[] => ⟨decide (q∈M.accept),1⟩
  | q,a::w =>
    let out := scanDFA (M.step q a) w
    ⟨out.value,out.steps+2⟩

omit [DecidableEq A] in
theorem scanDFA_exact (q : Q) (w : List A) :
    (scanDFA M q w).value=true ↔ w∈M.acceptsFrom q := by
  induction w generalizing q with
  | nil => rw [DFA.mem_acceptsFrom]; simp [scanDFA]
  | cons a w ih => exact ih (M.step q a)

omit [DecidableEq A] in
theorem scanDFA_steps (q : Q) (w : List A) : (scanDFA M q w).steps=1+2*w.length := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    change (scanDFA M (M.step q a) w).steps+2=_
    rw [ih,List.length_cons]
    omega

def recognizeDFA (w : Word A) : Work Bool := scanDFA M M.start w.toList

omit [DecidableEq A] in
theorem recognizeDFA_exact (w : Word A) : (recognizeDFA M w).value=true ↔ w.toList∈M.accepts :=
  scanDFA_exact M M.start w.toList

omit [DecidableEq A] in
theorem recognizeDFA_steps (w : Word A) : (recognizeDFA M w).steps=1+2*w.length :=
  scanDFA_steps M M.start w.toList

end Recognizer

end P13.Collect.BoundedWordEnumeration.Metered
