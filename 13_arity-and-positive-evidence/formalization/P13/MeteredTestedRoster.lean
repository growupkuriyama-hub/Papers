import P13.MeteredPassingNames
import P13.NativeLearnerTable

/-! Assemble the measured passing-name tables across validated rows,
source/destination sorts, and bounded ranks. The output is a literal
list of tagged productions, not an uncharged extraction from a Finset. -/
namespace P13.MCFG.TupleLearning.NativeLearner.Metered

open P11.FixedTyping P11.WordWork
open P13.MCFG.TupleLearning.Candidates
open P13.MCFG.TupleLearning.Candidates.Metered
open P13.MeteredDependent
open scoped BigOperators
variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f : ℕ}

local instance rosterWordEq : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

abbrev RowProgram (A : Type*) (f : ℕ) :=
  (r : ℕ) → (src : Fin r→Fin f) → (dst : Fin f) → Work (List (Operation A r src dst))

variable (s : PosWord A→ₙ* S) (red : Word A→Work (Word A)) (bs K : List (Word A))

def fromRow {r : ℕ} {src : Fin r→Fin f} {dst : Fin f} (p : Operation A r src dst) :
    Work (List (TaggedRule bs.toFinset f)) :=
  let names := passingNames s red bs K p
  let checked := names.value.attach
  let mk := fun v : {v // v∈names.value} =>
    testedRule bs.toFinset s (fun w => (red w).value) K.toFinset
      ⟨r,src,dst,(p,v.val)⟩ ((passingNames_exact s red bs K p v.val).mp v.property)
  ⟨checked.map mk,names.steps+checked.length*(r+4)+2⟩

theorem fromRow_mem {r : ℕ} {src : Fin r→Fin f} {dst : Fin f} (p : Operation A r src dst)
    (q : TaggedRule bs.toFinset f) : q∈(fromRow s red bs K p).value ↔
    ∃ v : RuleNames (A:=A) (src:=src) (dst:=dst),
      ∃ h : v∈namesTable bs.toFinset s (fun w => (red w).value) K.toFinset p,
        testedRule bs.toFinset s (fun w => (red w).value) K.toFinset ⟨r,src,dst,(p,v)⟩ h=q := by
  unfold fromRow
  rw [List.mem_map]
  constructor
  · rintro ⟨v,_,rfl⟩
    exact ⟨v.val,(passingNames_exact s red bs K p v.val).mp v.property,rfl⟩
  · rintro ⟨v,h,rfl⟩
    let z := ((passingNames_exact s red bs K p v).mpr h)
    exact ⟨⟨v,z⟩,List.mem_attach _ _,rfl⟩

theorem fromRow_bounds {r : ℕ} {src : Fin r→Fin f} {dst : Fin f} (p : Operation A r src dst)
    (b L M N : ℕ) (hb₀ : 1≤b) (hb : bs.length≤b) (hM : ∀ w∈bs,w.length≤M)
    (hL : (List.ofFn p.val.body).flatten.length≤L) (hLM : M≤L*(M+1))
    (hN : ∀ w,w.length≤displayBudget (dst.val+1) L M → (red w).steps≤N) :
    (fromRow s red bs K p).steps≤passingBudget r f (dst.val+1) b L M (mass K) N+
      (b^f*(b^f)^r)*(r+4)+2 ∧ (fromRow s red bs K p).value.length≤b^f*(b^f)^r := by
  obtain ⟨hs,hl⟩ := passingNames_steps s red bs K p b L M N hb₀ hb hM hL hLM hN
  constructor
  · unfold fromRow
    simp only [List.length_attach]
    exact Nat.add_le_add_right (Nat.add_le_add hs (Nat.mul_le_mul_right _ hl)) 2
  · simpa [fromRow] using hl


def fromSort (rows : RowProgram A f) (r : ℕ) (src : Fin r→Fin f) (dst : Fin f) :
    Work (List (TaggedRule bs.toFinset f)) :=
  (rows r src dst).thenDo (P11.WordWork.flatMap (fromRow s red bs K))

def fromRank (rows : RowProgram A f) (r : ℕ) : Work (List (TaggedRule bs.toFinset f)) :=
  let allSrc := tupleList (fun _ : Fin r => List.finRange f)
  let allDst := List.finRange f
  let go := P11.WordWork.flatMap (fun a => P11.WordWork.flatMap (fromSort s red bs K rows r a) allDst) allSrc.value
  ⟨go.value,allSrc.steps+f+go.steps+2⟩

def testedRoster (rows : RowProgram A f) (R : ℕ) : Work (List (TaggedRule bs.toFinset f)) :=
  let go := P11.WordWork.flatMap (fromRank s red bs K rows) (List.range (R+1))
  ⟨go.value,go.steps+R+2⟩

theorem testedRoster_exact (rows : RowProgram A f) (M : RowSource A f)
    (hM : ∀ r src dst (p : Operation A r src dst),p∈(rows r src dst).value ↔ p.val.body∈M r src dst)
    (R : ℕ) (q : TaggedRule bs.toFinset f) :
    q∈(testedRoster s red bs K rows R).value ↔
      q∈testedTable bs.toFinset s (fun w => (red w).value) K.toFinset M R := by
  simp only [testedRoster,fromRank,fromSort,Work.thenDo,flatMap_value,List.mem_flatMap,
    List.mem_range,tupleList_mem,List.mem_finRange,forall_true_left,forall_true_iff,true_and,fromRow_mem,hM]
  unfold testedTable
  rw [Finset.mem_image]
  constructor
  · rintro ⟨r,hr,src,dst,p,hp,v,hv,rfl⟩
    let a : Case A f := ⟨r,src,dst,(p,v)⟩
    have h := catalogue_complete bs.toFinset s (fun w => (red w).value) K.toFinset M R (Nat.le_of_lt_succ hr) p hp v hv
    exact ⟨⟨a,h⟩,Finset.mem_attach _ _,rfl⟩
  · rintro ⟨⟨⟨r,src,dst,p,v⟩,ha⟩,_,rfl⟩
    obtain ⟨hr,hp,hv⟩ := catalogue_sound bs.toFinset s (fun w => (red w).value) K.toFinset M R _ ha
    exact ⟨r,Nat.lt_succ_of_le hr,src,dst,p,hp,v,hv,rfl⟩

def sortBudget (rowSteps rowCount testSteps testCount : ℕ) :=
  rowSteps+2+rowCount*(testSteps+testCount+1)

theorem fromSort_bounds (rows : RowProgram A f) (r : ℕ) (src : Fin r→Fin f) (dst : Fin f)
    (U V C H : ℕ)
    (hR : (rows r src dst).steps≤U ∧ (rows r src dst).value.length≤V)
    (hT : ∀ p∈(rows r src dst).value,
      (fromRow s red bs K p).steps≤C ∧ (fromRow s red bs K p).value.length≤H) :
    (fromSort s red bs K rows r src dst).steps≤sortBudget U V C H ∧
      (fromSort s red bs K rows r src dst).value.length≤V*H := by
  obtain ⟨hs,hl⟩ := flatMap_bounds (fromRow s red bs K) (rows r src dst).value C H hT
  refine ⟨?_,hl.trans (Nat.mul_le_mul_right _ hR.2)⟩
  have hp := Nat.mul_le_mul_right (C+H+1) hR.2
  change (rows r src dst).steps+_+1≤_
  unfold sortBudget
  omega

def rankBudget (f r U V : ℕ) :=
  3+P13.MeteredDependent.debit f r+f+f^r*(2+f*(U+V+1+V))

theorem fromRank_bounds (rows : RowProgram A f) (r U V : ℕ)
    (h : ∀ src dst, (fromSort s red bs K rows r src dst).steps≤U ∧
      (fromSort s red bs K rows r src dst).value.length≤V) :
    (fromRank s red bs K rows r).steps≤rankBudget f r U V ∧
      (fromRank s red bs K rows r).value.length≤f^r*(f*V) := by
  let allSrc := tupleList (fun _ : Fin r => List.finRange f)
  let allDst := List.finRange f
  let go := fun a => P11.WordWork.flatMap (fromSort s red bs K rows r a) allDst
  have hSrc : allSrc.value.length≤f^r := tupleList_len_le _ f (fun _ => by simp)
  have hS := tupleList_steps (fun _ : Fin r => List.finRange f) f (fun _ => by simp)
  have hD (a : Fin r→Fin f) : (go a).steps≤1+f*(U+V+1) ∧ (go a).value.length≤f*V := by
    obtain ⟨hs,hl⟩ := flatMap_bounds (fromSort s red bs K rows r a) allDst U V (fun b _ => h a b)
    simpa [go,allDst] using And.intro hs hl
  obtain ⟨hs,hl⟩ := flatMap_bounds go allSrc.value (1+f*(U+V+1)) (f*V) (fun a _ => hD a)
  refine ⟨?_,hl.trans (Nat.mul_le_mul_right _ hSrc)⟩
  have hMono := Nat.mul_le_mul_right (2+f*(U+V+1+V)) hSrc
  have hEr : 1+f*(U+V+1)+f*V+1=2+f*(U+V+1+V) := by ring
  rw [hEr] at hs
  change allSrc.steps≤_ at hS
  change allSrc.steps+f+(P11.WordWork.flatMap go allSrc.value).steps+2≤_
  unfold rankBudget
  omega

def rosterBudget (R U V : ℕ) := 3+R+(R+1)*(U+V+1)

theorem testedRoster_bounds (rows : RowProgram A f) (R U V : ℕ)
    (h : ∀ r≤R,(fromRank s red bs K rows r).steps≤U ∧
      (fromRank s red bs K rows r).value.length≤V) :
    (testedRoster s red bs K rows R).steps≤rosterBudget R U V ∧
      (testedRoster s red bs K rows R).value.length≤(R+1)*V := by
  obtain ⟨hs,hl⟩ := flatMap_bounds (fromRank s red bs K rows) (List.range (R+1)) U V
    (fun r hr => h r (Nat.le_of_lt_succ (List.mem_range.mp hr)))
  rw [List.length_range] at hs hl
  refine ⟨?_,hl⟩
  change _+R+2≤_
  unfold rosterBudget
  omega

end P13.MCFG.TupleLearning.NativeLearner.Metered
