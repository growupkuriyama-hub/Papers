import P13.MeteredOrdinaryRows
import P13.NativeLearnerExecution

/-! The reduced compiler restricts valid rows to the old sparse
guard. Its finite letter/variable catalogue is generated without
assuming any particular target tree or grammar. -/
namespace P13.MCFG.MeteredCompilerRows

open P11.WordWork P13.MCFG.TupleLearning.NativeLearner
open scoped BigOperators
variable {A : Type*} [DecidableEq A] [Fintype A] {r f : ℕ} (src : Fin r→Fin f) (dst : Fin f)

abbrev RedFan (src : Fin r→Fin f) := fun j => (src j).val+1

def symbolAlphabet (ls : List A) : List (Symbol A (RedFan src)) :=
  ls.map Sum.inl++(enumerate (RedFan src)).map Sum.inr

omit [DecidableEq A] [Fintype A] in
theorem symbolAlphabet_full (ls : List A) (h : ∀ a,a∈ls) (sym : Symbol A (RedFan src)) :
    sym∈symbolAlphabet src ls := by
  cases sym with
  | inl a => exact List.mem_append_left _ (List.mem_map_of_mem (h a))
  | inr i => exact List.mem_append_right _ (List.mem_map_of_mem (allVariables i))

def unitExpand (x : Symbol A (RedFan src)) : Work (List (Symbol A (RedFan src))) := .ret [x]

omit [DecidableEq A] [Fintype A] in
theorem unitFlat (l : List (Symbol A (RedFan src))) :
    l.flatMap (fun x => (unitExpand src x).value)=l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [unitExpand,Work.ret,ih]

def sparseCheck (q : Good (A:=A) (d:=dst.val+1) (fan:=RedFan src)) : Work Bool :=
  let ps := (List.ofFn q.val.body).flatten
  ⟨ps.all (fun z => match z with | .inl _ => false | .inr _ => true) ||
      (decide (r=0) && decide (ps.length=1)),
    2+(dst.val+1)+3*ps.length⟩

def reducedRows (ls : List A) : Work (List (Good (A:=A) (d:=dst.val+1) (fan:=RedFan src))) :=
  let al := symbolAlphabet src ls
  let q := generate (d:=dst.val+1) al (max 1 (f*r)) (unitExpand src)
  let out := P11.WordWork.filter (sparseCheck src dst) q.value
  ⟨out.value,q.steps+out.steps+2*al.length+r+2⟩

theorem reducedRows_exact (ls : List A) (h : ∀ a,a∈ls) (q : Good (A:=A) (d:=dst.val+1) (fan:=RedFan src)) :
    q∈(reducedRows src dst ls).value ↔ q.val.body∈reducedSource r src dst := by
  change q∈(P11.WordWork.filter (sparseCheck src dst)
    (generate (d:=dst.val+1) (symbolAlphabet src ls) (max 1 (f*r)) (unitExpand src)).value).value ↔ _
  rw [filter_value,List.mem_filter,generate_mem]
  unfold reducedSource
  rw [Finset.mem_filter]
  simp only [sparseCheck]
  refine and_congr ?_ ?_
  swap
  · simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine or_congr ?_ Iff.rfl
    constructor <;> intro hh x hx <;> cases x <;> exact hh _ hx
  unfold TemplateEnumeration.goodRowTable
  rw [Finset.mem_filter,TemplateValidation.validate_complete]
  simp only [Option.isSome_some,and_true]
  constructor
  · rintro ⟨code,hC,he⟩
    have h' : code=q.val.body := funext (fun i => by simpa only [unitFlat] using he i)
    subst code
    exact (TemplateEnumeration.rowTable_exact _ _).mpr (fun i => (hC i).1)
  · intro hn
    exact ⟨q.val.body,fun i => ⟨(TemplateEnumeration.rowTable_exact _ _).mp hn i,
      fun a _ => symbolAlphabet_full src ls h a⟩,fun i => unitFlat src _⟩

def redBudget (d r F b : ℕ) :=
  let cap := max 1 (F*r)
  let tokens := b+r*F
  let rowBound := ((tokens+1)^cap)^d
  3+generateBudget tokens d r cap F 1 1+rowBound*(3+d+3*d*cap)+2*tokens+r

omit [Fintype A] in
theorem reducedRows_steps (ls : List A) (b : ℕ) (hb : ls.length≤b) :
    (reducedRows src dst ls).steps≤redBudget (dst.val+1) r f b := by
  let al := symbolAlphabet src ls
  let d := dst.val+1
  let n := b+r*f
  let cap := max 1 (f*r)
  let q := generate (d:=d) al cap (unitExpand src)
  let out := P11.WordWork.filter (sparseCheck src dst) q.value
  have ha : al.length≤n := by
    simp only [al,symbolAlphabet,List.length_append,List.length_map,n,variables_length]
    have h : (∑ j : Fin r,(RedFan src) j)≤∑ _ : Fin r,f :=
      Finset.sum_le_sum (fun j _ => (src j).isLt)
    exact Nat.add_le_add hb (by simpa using h)
  obtain ⟨hc,hl⟩ := generate_steps (d:=d) al n cap f 1 1 (unitExpand src) ha
    (by intros; exact ⟨le_rfl,le_rfl⟩) (fun j => (src j).isLt)
  have hf (x : Good (A:=A) (d:=d) (fan:=RedFan src)) (hx : x∈q.value) :
      (sparseCheck src dst x).steps≤2+d+3*d*cap := by
    have hB : ∀ i,(x.val.body i).length≤cap := by
      obtain ⟨cd,hC,he⟩ := (generate_mem al cap (unitExpand src) x).mp hx
      intro i
      have ht := he i
      rw [unitFlat] at ht
      exact ht ▸ (hC i).1
    have hS : (List.ofFn x.val.body).flatten.length≤d*cap := by
      rw [List.length_flatten,List.map_ofFn,List.sum_ofFn]
      have h := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈(Finset.univ : Finset (Fin d))) => hB i)
      simpa [Function.comp_def] using h
    unfold sparseCheck
    rw [Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hS) _
  have ht := filter_steps (sparseCheck src dst) q.value (2+d+3*d*cap) hf
  have hP := Nat.mul_le_mul_left 2 ha
  have hQ : q.value.length*(3+d+3*d*cap)≤((n+1)^cap)^d*(3+d+3*d*cap) :=
    Nat.mul_le_mul_right _ hl
  change q.steps≤generateBudget n d r cap f 1 1 at hc
  change out.steps≤1+q.value.length*(2+d+3*d*cap+1) at ht
  change q.steps+out.steps+2*al.length+r+2≤_
  change _≤3+generateBudget n d r cap f 1 1+((n+1)^cap)^d*(3+d+3*d*cap)+2*n+r
  have hC : 2+d+3*d*cap+1=3+d+3*d*cap := by omega
  rw [hC] at ht
  omega

end P13.MCFG.MeteredCompilerRows
