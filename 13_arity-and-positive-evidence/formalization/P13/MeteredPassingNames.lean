import P13.MeteredCompilerNames

/-! The metered compiler's exact per-template table of passing
name pairs. Completeness uses the very same context for the two
observations, not two independent existential tests. -/
namespace P13.MCFG.TupleLearning.Candidates.Metered

open P11.FixedTyping P11.WordWork
variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S]
variable {f r : ℕ} {src : Fin r→Fin f} {dst : Fin f}

local instance meteredPassingWordEq : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def passingNames (s : PosWord A →ₙ* S) (red : Word A→Work (Word A))
    (bs K : List (Word A)) (p : Operation A r src dst) :
    Work (List (RuleNames (A:=A) (src:=src) (dst:=dst))) :=
  let pos := positivePool bs
  let nm := nameChoices src dst pos.value
  let ex := exteriorChoices bs pos.value (dst.val+1)
  let result := P11.WordWork.filter
    (fun x => any (fun e => commonTest s red K p e x.1 x.2) ex.value) nm.value
  ⟨result.value,pos.steps+nm.steps+ex.steps+result.steps+2⟩

theorem passingNames_exact (s : PosWord A →ₙ* S) (red : Word A→Work (Word A))
    (bs K : List (Word A)) (p : Operation A r src dst) (v : RuleNames (A:=A) (src:=src) (dst:=dst)) :
    v∈(passingNames s red bs K p).value ↔
      v∈namesTable bs.toFinset s (fun w => (red w).value) K.toFinset p := by
  rcases v with ⟨x,ys⟩
  rw [namesTable,Finset.mem_filter]
  change _ ↔ (x,ys)∈(tuples bs.toFinset (dst.val+1) ×ˢ inputs bs.toFinset (src:=src)) ∧ _
  rw [Finset.mem_product]
  simp only [passingNames,filter_value,List.mem_filter,nameChoices_mem,positivePool_mem,
    any_spec,commonTest_exact,exteriorChoices_mem,tuple_exact,inputs_exact,List.mem_toFinset]
  refine and_congr_right (fun _ => exists_congr (fun e => ?_))
  refine and_congr ?_ Iff.rfl
  obtain ⟨l,g,h⟩ := e
  change _ ↔ (l,g,h)∈bs.toFinset ×ˢ (tuples bs.toFinset (dst.val+1-1) ×ˢ bs.toFinset)
  simp only [Finset.mem_product,tuple_exact,List.mem_toFinset]

def passingBudget (r f d B L M K N : ℕ) :=
  4+3*B+nameBudget r f B+exteriorBudget d B+
    (B^f*(B^f)^r)*(2+B^2*B^(d-1)*(commonBudget d L M K N+1))

theorem passingNames_steps (s : PosWord A →ₙ* S) (red : Word A→Work (Word A))
    (bs K : List (Word A)) (p : Operation A r src dst) (B L M N : ℕ)
    (hB : 1≤B) (hb : bs.length≤B) (hM : ∀ w∈bs,w.length≤M)
    (hL : (List.ofFn p.val.body).flatten.length≤L) (hLM : M≤L*(M+1))
    (hN : ∀ w,w.length≤displayBudget (dst.val+1) L M → (red w).steps≤N) :
    (passingNames s red bs K p).steps≤passingBudget r f (dst.val+1) B L M (mass K) N ∧
      (passingNames s red bs K p).value.length ≤ B^f*(B^f)^r := by
  let d := dst.val+1
  let pos := positivePool bs
  let nm := nameChoices src dst pos.value
  let ex := exteriorChoices bs pos.value d
  let check := fun (x : RuleNames (A:=A) (src:=src) (dst:=dst)) =>
    any (fun e => commonTest s red K p e x.1 x.2) ex.value
  let result := P11.WordWork.filter check nm.value
  let C := commonBudget d L M (mass K) N
  obtain ⟨hpS,hpL⟩ := positivePool_bounds bs
  obtain ⟨hnS,hnL⟩ := nameChoices_bounds src dst pos.value B hB (hpL.trans hb)
  obtain ⟨heS,heL⟩ := exteriorChoices_bounds bs pos.value d B hb (hpL.trans hb)
  have hc (x : RuleNames (A:=A) (src:=src) (dst:=dst)) (hx : x∈nm.value) :
      (check x).steps≤1+B^2*B^(d-1)*(C+1) := by
    have hX := (nameChoices_mem src dst pos.value x).mp hx
    have h := any_steps (fun e => commonTest s red K p e x.1 x.2) ex.value C (fun e he => by
      obtain ⟨hl,hg,hr⟩ := (exteriorChoices_mem bs pos.value d e).mp he
      exact commonTest_steps s red K p e x.1 x.2 L M N hL
        (fun j i => hM _ ((positivePool_mem bs _).mp (hX.2 j i)))
        (fun i => hM _ ((positivePool_mem bs _).mp (hX.1 i)))
        ⟨hM _ hl,fun i => hM _ ((positivePool_mem bs _).mp (hg i)),hM _ hr⟩ hN hLM)
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ heL) 1)
  have hT := filter_steps check nm.value (1+B^2*B^(d-1)*(C+1)) hc
  refine ⟨?_,?_⟩
  · change pos.steps+nm.steps+ex.steps+result.steps+2≤_
    have hP := Nat.mul_le_mul_left 3 hb
    have hQ := Nat.mul_le_mul_right (2+B^2*B^(d-1)*(C+1)) hnL
    change nm.value.length*(2+B^2*B^(d-1)*(C+1))≤_ at hQ
    change nm.steps≤_ at hnS
    change ex.steps≤_ at heS
    change pos.steps≤_ at hpS
    change result.steps≤_ at hT
    change _≤4+3*B+nameBudget r f B+exteriorBudget d B+
      (B^f*(B^f)^r)*(2+B^2*B^(d-1)*(C+1))
    rw [show 1+B^2*B^(d-1)*(C+1)+1=2+B^2*B^(d-1)*(C+1) by omega] at hT
    omega
  · change result.value.length≤_
    change (P11.WordWork.filter check nm.value).value.length≤_
    rw [filter_value]
    exact (List.length_filter_le ..).trans hnL

end P13.MCFG.TupleLearning.Candidates.Metered
