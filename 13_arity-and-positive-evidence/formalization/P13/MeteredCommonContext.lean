import P13.MeteredObservedPool
import P13.TupleRuleTests
import P13.CollectRuntime

/-! One common-context test, with explicit row spelling, observer
evaluation, construction of the two displayed words, and comparisons
against every supplied datum. The reduced variant uses the measured
collector, not an oracle for normalized-word equality. -/
namespace P13.MCFG.TupleLearning.Candidates.Metered

open P11.FixedTyping P11.WordWork P13.TupleContext
open P13.MCFG.QueryChart
open scoped BigOperators

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S]
variable (s : PosWord A →ₙ* S)
local instance meteredObserverTypeEq : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))

def observe : List A → Work (WithOne S)
  | [] => ⟨1,1⟩
  | a::w =>
    let z := observe w
    ⟨(s (letter a) : WithOne S)*z.value,z.steps+2⟩

omit [DecidableEq A] [DecidableEq S] in
theorem observe_exact (w : List A) : (observe s w).value=extendTyping s (FreeMonoid.ofList w) := by
  induction w with
  | nil => simp [observe]
  | cons a w ih =>
    rw [FreeMonoid.ofList_cons,map_mul]
    change (s (letter a) : WithOne S)*(observe s w).value=_
    rw [ih]
    exact congrArg (fun z : WithOne S => z*extendTyping s (FreeMonoid.ofList w))
      (extendTyping_pos s (letter a)).symm

omit [DecidableEq A] [DecidableEq S] in
theorem observe_steps (w : List A) : (observe s w).steps=1+2*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (observe s w).steps+2=1+2*(w.length+1)
    rw [ih]
    omega

def sameType {d : ℕ} (x y : Tuple A d) : Work Bool :=
  all (fun i : Fin d => (observe s (x i).val.toList).thenDo (fun u =>
    (observe s (y i).val.toList).thenDo (eqAtom u))) (List.finRange d)

omit [DecidableEq A] in
theorem sameType_exact {d : ℕ} (x y : Tuple A d) :
    (sameType s x y).value=true ↔ type s x=type s y := by
  rw [funext_iff]
  simp only [sameType,all_spec,List.mem_finRange,forall_true_left,Work.thenDo,eqAtom,
    observe_exact,FreeMonoid.ofList_toList,extendTyping_pos,decide_eq_true_eq,type]
  exact ⟨fun h i => Option.some.inj (h i),fun h i => congrArg Option.some (h i)⟩

omit [DecidableEq A] in
theorem sameType_steps {d : ℕ} (x y : Tuple A d) (B C : ℕ) (hB : ∀ i,(x i).val.length≤B)
    (hC : ∀ i,(y i).val.length≤C) :
    (sameType s x y).steps≤1+d*(6+2*B+2*C) := by
  have h := all_steps (fun i : Fin d => (observe s (x i).val.toList).thenDo (fun u =>
    (observe s (y i).val.toList).thenDo (eqAtom u))) (List.finRange d) (5+2*B+2*C) (by
      intro i _
      simp only [Work.thenDo,eqAtom,observe_steps]
      have := hB i
      have := hC i
      change 1+2*(x i).val.length+(1+2*(y i).val.length+1+1)+1≤_
      omega)
  rw [List.length_finRange] at h
  unfold sameType
  convert h using 1
  ring

def filled {d : ℕ} (E : TupleContext A d) (x : Tuple A d) : Work (Word A) :=
  let w := E.fill x
  ⟨w,1+3*w.length+4*d⟩

omit [DecidableEq A] in
theorem filled_length_bound {d : ℕ} (E : TupleContext A d) (x : Tuple A d)
    (L M : ℕ) (hL : E.left.length≤L) (hR : E.right.length≤L)
    (hG : ∀ i,(E.gaps i).val.length≤L) (hX : ∀ i,(x i).val.length≤M) :
    (filled E x).value.length≤2*L+d*(M+L) := by
  change (E.fill x).length≤_
  rw [length_fill]
  have hD : (∑ i : Fin d,(E.afterHole i).length)≤d*L := by
    calc
      _ ≤ ∑ _ : Fin d,L := Finset.sum_le_sum (fun i _ => by
        unfold afterHole
        split
        · exact hG _
        · exact Nat.zero_le _)
      _ = _ := by simp
  have hT : totalLength x≤d*M := by
    unfold totalLength
    rw [List.sum_ofFn]
    calc
      _ ≤ ∑ _ : Fin d,M := Finset.sum_le_sum (fun i _ => hX i)
      _ = _ := by simp
  unfold exteriorLength
  rw [List.sum_ofFn,Nat.mul_add,Nat.two_mul]
  omega

omit [DecidableEq A] in
theorem filled_steps {d : ℕ} (E : TupleContext A d) (x : Tuple A d) (L M : ℕ)
    (hL : E.left.length≤L) (hR : E.right.length≤L)
    (hG : ∀ i,(E.gaps i).val.length≤L) (hX : ∀ i,(x i).val.length≤M) :
    (filled E x).steps≤1+3*(2*L+d*(M+L))+4*d :=
  Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (filled_length_bound E x L M hL hR hG hX)) 1) _

def observed (reduce : Word A→Work (Word A)) (K : List (Word A)) (w : Word A) : Work Bool :=
  (reduce w).thenDo (fun u => any (fun v => wordCmp v u) K)

theorem observed_exact (reduce : Word A→Work (Word A)) (K : List (Word A)) (w : Word A) :
    (observed reduce K w).value=true ↔ (reduce w).value∈K := by
  simp only [observed,Work.thenDo,any_spec,wordCmp_exact]
  constructor
  · rintro ⟨a,ha,he⟩
    exact he ▸ ha
  · intro h
    exact ⟨_,h,rfl⟩

theorem observed_steps (reduce : Word A→Work (Word A)) (K : List (Word A)) (w : Word A) :
    (observed reduce K w).steps≤(reduce w).steps+2+(mass K)*(mass K+2) := by
  have h := any_steps (fun v => wordCmp v (reduce w).value) K (mass K+1)
    (fun v hv => (eqWord_steps _ _).trans (Nat.add_le_add_right (member_length_le_mass hv) 1))
  change _≤1+K.length*(mass K+2) at h
  have hL := Nat.mul_le_mul_right (mass K+2) (mass_length K)
  change (reduce w).steps+(any (fun v => wordCmp v (reduce w).value) K).steps+1≤_
  omega

def ordinaryReduce (w : Word A) : Work (Word A) := .ret w

def collectedReduce [Fintype A] [Fintype S] (allowance : ℕ) (w : Word A) : Work (Word A) :=
  let ans := P13.Collect.normalizeMetered s allowance w
  ⟨ans.1,ans.2⟩

theorem collectedReduce_exact [Fintype A] [Fintype S] (allowance : ℕ) (w : Word A) :
    (collectedReduce s allowance w).value=P13.Collect.normalize s w :=
  P13.Collect.normalizeMetered_fst s allowance w

end P13.MCFG.TupleLearning.Candidates.Metered
