import P13.MeteredBoundedLists
import P13.MeteredTemplateValidation
import P13.BlockTemplateSearch

/-! Executable row candidates for both compiler modes. An ordinary
token is a literal block or a variable address; a reduced token is a
single symbol. Only validated rows are emitted. -/
namespace P13.MCFG.MeteredCompilerRows

open P11.WordWork P11.FixedTyping
open P13.MeteredDependent TemplateValidation.Metered

variable {A T : Type*} {r d : ℕ} {fan : Fin r→ℕ}

abbrev Good := {p : Rule A d fan // p.Ordered ∧ p.NonAdjacent}

def buildRows (expand : T→Work (List (Symbol A fan))) (code : Fin d→List T) :
    Work (Fin d→List (Symbol A fan)) :=
  let rows := fun i => P11.WordWork.flatMap expand (code i)
  ⟨fun i => (rows i).value,1+∑ i,(rows i).steps⟩

def translate (expand : T→Work (List (Symbol A fan))) (code : Fin d→List T) :
    Work (List (Good (A:=A) (d:=d) (fan:=fan))) :=
  (buildRows expand code).thenDo (fun rows =>
    let v := validateWork rows
    ⟨v.value.toList,v.steps+1⟩)

def generate (alphabet : List T) (cap : ℕ) (expand : T→Work (List (Symbol A fan))) :
    Work (List (Good (A:=A) (d:=d) (fan:=fan))) :=
  let z := P13.MeteredBoundedLists.lists alphabet cap
  let t := tupleList (fun _ : Fin d => z.value)
  let v := P11.WordWork.flatMap (translate expand) t.value
  ⟨v.value,z.steps+t.steps+v.steps+2⟩

theorem generate_mem [DecidableEq A] (alphabet : List T) (cap : ℕ)
    (expand : T→Work (List (Symbol A fan))) (q : Good (A:=A) (d:=d) (fan:=fan)) :
    q∈(generate alphabet cap expand).value ↔
      ∃ code : Fin d→List T, (∀ i,(code i).length≤cap ∧ ∀ a∈code i,a∈alphabet) ∧
        ∀ i, (code i).flatMap (fun a => (expand a).value)=q.val.body i := by
  unfold generate
  simp only [flatMap_value,List.mem_flatMap,tupleList_mem,P13.MeteredBoundedLists.lists_mem]
  constructor
  · rintro ⟨code,hc,hq⟩
    refine ⟨code,hc,?_⟩
    change q∈(validateWork ((buildRows expand code).value)).value.toList at hq
    rw [validateWork_exact,Option.mem_toList] at hq
    intro i
    have h := TemplateValidation.validate_sound hq
    have hi := congrFun h i
    simpa only [buildRows,flatMap_value] using hi.symm
  · rintro ⟨code,hc,he⟩
    refine ⟨code,hc,?_⟩
    change q∈(validateWork ((buildRows expand code).value)).value.toList
    rw [validateWork_exact,Option.mem_toList,show (buildRows expand code).value=q.val.body from
      funext (fun i => (flatMap_value expand (code i)).trans (he i))]
    exact TemplateValidation.validate_complete q

def candidateBudget (d r cap F L C : ℕ) :=
  3+d*(1+cap*(C+L+1))+validationBudget d r F (d*(cap*L))

theorem translate_bounds (alphabet : List T) (cap F L C : ℕ)
    (expand : T→Work (List (Symbol A fan))) (code : Fin d→List T)
    (hc : ∀ i,(code i).length≤cap ∧ ∀ a∈code i,a∈alphabet)
    (hA : ∀ a∈alphabet,(expand a).steps≤C ∧ (expand a).value.length≤L)
    (hF : ∀ j,fan j≤F) :
    (translate expand code).steps≤candidateBudget d r cap F L C ∧
      (translate expand code).value.length≤1 := by
  let rows := fun i => P11.WordWork.flatMap expand (code i)
  have hRow (i : Fin d) : (rows i).steps≤1+cap*(C+L+1) ∧ (rows i).value.length≤cap*L := by
    obtain ⟨hS,hL⟩ := flatMap_bounds expand (code i) C L (fun a ha => hA a ((hc i).2 a ha))
    exact ⟨hS.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hc i).1) 1),
      hL.trans (Nat.mul_le_mul_right _ (hc i).1)⟩
  have hs : (∑ i,(rows i).steps)≤d*(1+cap*(C+L+1)) := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hRow i).1)
    simpa using h
  have hl : (List.ofFn ((buildRows expand code).value)).flatten.length≤d*(cap*L) := by
    rw [List.length_flatten,List.map_ofFn,List.sum_ofFn]
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hRow i).2)
    simpa [buildRows,rows] using h
  let v := validateWork ((buildRows expand code).value)
  have hv := validateWork_steps ((buildRows expand code).value) F (d*(cap*L)) hF hl
  refine ⟨?_,?_⟩
  · change 1+(∑ i,(rows i).steps)+(v.steps+1)+1≤_
    change v.steps≤_ at hv
    unfold candidateBudget
    omega
  · change v.value.toList.length≤1
    cases v.value <;> simp

def generateBudget (b d r cap F L C : ℕ) :=
  3+P13.MeteredBoundedLists.debit b cap+P13.MeteredDependent.debit ((b+1)^cap) d+
    ((b+1)^cap)^d*(candidateBudget d r cap F L C+2)

theorem generate_steps (alphabet : List T) (b cap F L C : ℕ)
    (expand : T→Work (List (Symbol A fan))) (hb : alphabet.length≤b)
    (hA : ∀ a∈alphabet,(expand a).steps≤C ∧ (expand a).value.length≤L)
    (hF : ∀ j,fan j≤F) :
    (generate (d:=d) alphabet cap expand).steps≤generateBudget b d r cap F L C ∧
      (generate (d:=d) alphabet cap expand).value.length≤((b+1)^cap)^d := by
  let z := P13.MeteredBoundedLists.lists alphabet cap
  let t := tupleList (fun _ : Fin d => z.value)
  let v := P11.WordWork.flatMap (translate expand) t.value
  obtain ⟨hzL,hzS⟩ := P13.MeteredBoundedLists.lists_bounds alphabet cap b hb
  have htL : t.value.length≤((b+1)^cap)^d := tupleList_len_le _ _ (fun _ => hzL)
  have htS : t.steps≤P13.MeteredDependent.debit ((b+1)^cap) d :=
    tupleList_steps _ _ (fun _ => hzL)
  obtain ⟨hvS,hvL⟩ := flatMap_bounds (translate expand) t.value (candidateBudget d r cap F L C) 1
    (fun code h => translate_bounds alphabet cap F L C expand code
      (fun i => (P13.MeteredBoundedLists.lists_mem alphabet cap _).mp ((tupleList_mem _ _).mp h i))
      hA hF)
  change v.steps≤_ at hvS
  change v.value.length≤_ at hvL
  rw [Nat.mul_one] at hvL
  refine ⟨?_,hvL.trans htL⟩
  change z.steps+t.steps+v.steps+2≤_
  have hM := Nat.mul_le_mul_right (candidateBudget d r cap F L C+2) htL
  have hV : v.steps≤1+t.value.length*(candidateBudget d r cap F L C+2) := hvS
  change z.steps≤_ at hzS
  unfold generateBudget
  omega

end P13.MCFG.MeteredCompilerRows
