import P13.MeteredTestAssembly
import P13.MeteredCompilerRows

/-! Enumerate common exteriors and tuple-valued names directly from the
same supplied pool list. A repeated choice is harmless; all members of
the original finite name table are emitted. -/
namespace P13.MCFG.TupleLearning.Candidates.Metered

open P11.FixedTyping P11.WordWork P13.MeteredDependent
open scoped BigOperators
variable {A : Type*} [DecidableEq A]

local instance meteredNamesWordEq : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def positiveChoices (u : Word A) : Work (List (PosWord A)) :=
  ⟨if h : u=1 then [] else [⟨u,h⟩],1⟩

def positivePool (bs : List (Word A)) : Work (List (PosWord A)) :=
  P11.WordWork.flatMap positiveChoices bs

theorem positivePool_mem (bs : List (Word A)) (x : PosWord A) :
    x∈(positivePool bs).value ↔ x.val∈bs := by
  rw [positivePool,flatMap_value,List.mem_flatMap]
  constructor
  · rintro ⟨u,hu,hx⟩
    unfold positiveChoices at hx
    by_cases he : u=1
    · simp [he] at hx
    · have heq := List.mem_singleton.mp (show x∈[⟨u,he⟩] by simpa [he] using hx)
      exact congrArg Subtype.val heq ▸ hu
  · intro h
    refine ⟨x.val,h,?_⟩
    simp [positiveChoices,x.property]

theorem positivePool_bounds (bs : List (Word A)) :
    (positivePool bs).steps≤1+3*bs.length ∧ (positivePool bs).value.length≤bs.length := by
  obtain ⟨hs,hl⟩ := flatMap_bounds positiveChoices bs 1 1 (fun u _ => by
    by_cases hu : u=1 <;> simp [positiveChoices,hu])
  simpa [positivePool,Nat.mul_comm] using And.intro hs hl

def nameChoices {f r : ℕ} (src : Fin r→Fin f) (dst : Fin f) (ps : List (PosWord A)) :
    Work (List (RuleNames (A:=A) (src:=src) (dst:=dst))) :=
  let target := tupleList (fun _ : Fin (dst.val+1) => ps)
  let children := fun j : Fin r => tupleList (fun _ : Fin ((src j).val+1) => ps)
  let ins := tupleList (fun j => (children j).value)
  let q := P11.WordWork.flatMap (fun x => P11.WordWork.map (fun y => Work.ret (x,y)) ins.value) target.value
  ⟨q.value,target.steps+(∑ j,(children j).steps)+ins.steps+q.steps+2⟩

omit [DecidableEq A] in
theorem nameChoices_mem {f r : ℕ} (src : Fin r→Fin f) (dst : Fin f) (ps : List (PosWord A))
    (p : RuleNames (A:=A) (src:=src) (dst:=dst)) :
    p∈(nameChoices src dst ps).value ↔ (∀ i,p.1 i∈ps) ∧ ∀ j i,p.2 j i∈ps := by
  rcases p with ⟨x,ys⟩
  simp only [nameChoices,flatMap_value,List.mem_flatMap,tupleList_mem,map_value,List.mem_map,
    Work.ret,Prod.mk.injEq]
  constructor
  · rintro ⟨a,ha,b,hb,rfl,rfl⟩
    exact ⟨ha,hb⟩
  · rintro ⟨ha,hb⟩
    exact ⟨x,ha,ys,hb,rfl⟩

def nameBudget (r f B : ℕ) :=
  3+(r+1)*P13.MeteredDependent.debit B f+P13.MeteredDependent.debit (B^f) r+
    B^f*(2+3*(B^f)^r)

omit [DecidableEq A] in
theorem nameChoices_bounds {f r : ℕ} (src : Fin r→Fin f) (dst : Fin f)
    (ps : List (PosWord A)) (B : ℕ) (hB : 1≤B) (hp : ps.length≤B) :
    (nameChoices src dst ps).steps≤nameBudget r f B ∧
      (nameChoices src dst ps).value.length≤B^f*(B^f)^r := by
  let target := tupleList (fun _ : Fin (dst.val+1) => ps)
  let children := fun j : Fin r => tupleList (fun _ : Fin ((src j).val+1) => ps)
  let ins := tupleList (fun j => (children j).value)
  let fn := fun (x : Objects A f dst) => P11.WordWork.map (fun y => Work.ret (x,y)) ins.value
  let q := P11.WordWork.flatMap fn target.value
  have hT : target.value.length≤B^f :=
    (tupleList_len_le _ B (fun _ => hp)).trans (Nat.pow_le_pow_right hB dst.isLt)
  have hTS : target.steps≤P13.MeteredDependent.debit B f :=
    (tupleList_steps _ B (fun _ => hp)).trans (P13.MCFG.QueryChart.debit_mono B dst.isLt)
  have hCL (j : Fin r) : (children j).value.length≤B^f :=
    (tupleList_len_le _ B (fun _ => hp)).trans (Nat.pow_le_pow_right hB (src j).isLt)
  have hCS : (∑ j,(children j).steps)≤r*P13.MeteredDependent.debit B f := by
    have h (j : Fin r) : (children j).steps≤P13.MeteredDependent.debit B f :=
      (tupleList_steps _ B (fun _ => hp)).trans (P13.MCFG.QueryChart.debit_mono B (src j).isLt)
    have H := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)
    simpa using H
  have hIL : ins.value.length≤(B^f)^r := tupleList_len_le _ _ hCL
  have hIS : ins.steps≤P13.MeteredDependent.debit (B^f) r := tupleList_steps _ _ hCL
  obtain ⟨hQS,hQL⟩ := flatMap_bounds fn target.value (1+2*(B^f)^r) ((B^f)^r) (fun x _ => by
    constructor
    · have h := map_steps (fun y => Work.ret (x,y)) ins.value 1 (fun _ _ => le_rfl)
      exact h.trans (by
        have h' := Nat.mul_le_mul_right (1+1) hIL
        omega)
    · simpa [fn,map_value] using hIL)
  change q.value.length≤_ at hQL
  refine ⟨?_,hQL.trans (Nat.mul_le_mul_right _ hT)⟩
  change target.steps+(∑ j,(children j).steps)+ins.steps+q.steps+2≤_
  change q.steps≤_ at hQS
  have hA : 1+2*(B^f)^r+(B^f)^r+1=2+3*(B^f)^r := by omega
  rw [hA] at hQS
  have hm := Nat.mul_le_mul_right (2+3*(B^f)^r) hT
  unfold nameBudget
  rw [Nat.add_mul,Nat.one_mul]
  omega

def exteriorChoices (bs : List (Word A)) (ps : List (PosWord A)) (d : ℕ) :
    Work (List (ContextCode (A:=A) d)) :=
  let gap := tupleList (fun _ : Fin (d-1) => ps)
  let ends := tupleList (fun _ : Fin 2 => bs)
  let out := P11.WordWork.flatMap (fun es =>
    P11.WordWork.map (fun gs => Work.ret (es 0,gs,es 1)) gap.value) ends.value
  ⟨out.value,gap.steps+ends.steps+out.steps+2⟩

omit [DecidableEq A] in
theorem exteriorChoices_mem (bs : List (Word A)) (ps : List (PosWord A)) (d : ℕ) (e : ContextCode (A:=A) d) :
    e∈(exteriorChoices bs ps d).value ↔ e.1∈bs ∧ (∀ i,e.2.1 i∈ps) ∧ e.2.2∈bs := by
  obtain ⟨l,g,h⟩ := e
  simp only [exteriorChoices,flatMap_value,List.mem_flatMap,tupleList_mem,map_value,List.mem_map,Work.ret,Prod.mk.injEq]
  constructor
  · rintro ⟨es,he,gs,hg,rfl,rfl,rfl⟩
    exact ⟨he 0,hg,he 1⟩
  · rintro ⟨hl,hg,hh⟩
    let es (i : Fin 2) := if i=0 then l else h
    refine ⟨es,?_,g,hg,by simp [es],rfl,by simp [es]⟩
    intro i
    by_cases hi : i=0
    · simpa [es,hi] using hl
    · simpa [es,hi] using hh

def exteriorBudget (d B : ℕ) :=
  3+P13.MeteredDependent.debit B (d-1)+P13.MeteredDependent.debit B 2+
    B^2*(2+3*B^(d-1))

omit [DecidableEq A] in
theorem exteriorChoices_bounds (bs : List (Word A)) (ps : List (PosWord A)) (d B : ℕ)
    (hB : bs.length≤B) (hP : ps.length≤B) :
    (exteriorChoices bs ps d).steps≤exteriorBudget d B ∧
      (exteriorChoices bs ps d).value.length≤B^2*B^(d-1) := by
  let gap := tupleList (fun _ : Fin (d-1) => ps)
  let ends := tupleList (fun _ : Fin 2 => bs)
  let fn := fun (es : Fin 2→Word A) => P11.WordWork.map (fun gs => Work.ret (es 0,gs,es 1)) gap.value
  let out := P11.WordWork.flatMap fn ends.value
  have hg : gap.value.length≤B^(d-1) := tupleList_len_le _ B (fun _ => hP)
  have he : ends.value.length≤B^2 := tupleList_len_le _ B (fun _ => hB)
  have hgS : gap.steps≤P13.MeteredDependent.debit B (d-1) := tupleList_steps _ B (fun _ => hP)
  have heS : ends.steps≤P13.MeteredDependent.debit B 2 := tupleList_steps _ B (fun _ => hB)
  obtain ⟨hs,hl⟩ := flatMap_bounds fn ends.value (1+2*B^(d-1)) (B^(d-1)) (fun es _ => by
    constructor
    · have h := map_steps (fun gs => Work.ret (es 0,gs,es 1)) gap.value 1 (fun _ _ => le_rfl)
      exact h.trans (by have h' := Nat.mul_le_mul_right (1+1) hg; omega)
    · simpa [fn,map_value] using hg)
  change out.value.length≤_ at hl
  refine ⟨?_,hl.trans (Nat.mul_le_mul_right _ he)⟩
  change gap.steps+ends.steps+out.steps+2≤_
  change out.steps≤_ at hs
  have hA : 1+2*B^(d-1)+B^(d-1)+1=2+3*B^(d-1) := by omega
  rw [hA] at hs
  have hm := Nat.mul_le_mul_right (2+3*B^(d-1)) he
  unfold exteriorBudget
  omega

end P13.MCFG.TupleLearning.Candidates.Metered
