import P13.MeteredTestedRoster

/-! Add the two start-symbol inventories to the tested productions.
Raw words are paid for literally, and adding a start link executes
the same measured normalizer/data check as the rule tests. -/
namespace P13.MCFG.TupleLearning.NativeLearner.Metered

open P11.FixedTyping P11.WordWork
open P13.MCFG.TupleLearning.Candidates
open P13.MCFG.TupleLearning.Candidates.Metered
variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f : ℕ}

local instance rawRosterWordEq : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

variable (bs : List (Word A))

def rawLiterals (K : List (Word A)) : Work (List (TaggedRule bs.toFinset f)) :=
  P11.WordWork.flatMap (fun w => ⟨if h : w=1 then [] else [dataLiteral bs.toFinset ⟨w,h⟩],
    w.length+2⟩) K

theorem rawLiterals_mem (K : List (Word A)) (q : TaggedRule bs.toFinset f) :
    q∈(rawLiterals bs K).value ↔ q∈dataTable bs.toFinset K.toFinset := by
  rw [rawLiterals,flatMap_value,List.mem_flatMap,dataTable,Finset.mem_image]
  constructor
  · rintro ⟨w,hw,hq⟩
    by_cases hp : w=1
    · simp [hp] at hq
    · have he := List.mem_singleton.mp (show q∈[dataLiteral bs.toFinset ⟨w,hp⟩] by simpa [hp] using hq)
      have hd : w∈K.toFinset.filter (fun v => v≠1) := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw,hp⟩
      exact ⟨⟨w,hd⟩,Finset.mem_attach _ _,he.symm⟩
  · rintro ⟨⟨w,hw⟩,_,rfl⟩
    obtain ⟨hd,hp⟩ := Finset.mem_filter.mp hw
    exact ⟨w,List.mem_toFinset.mp hd,by simp [hp]⟩

theorem rawLiterals_bounds (K : List (Word A)) :
    (rawLiterals (f:=f) bs K).steps≤1+mass K*(mass K+4) ∧
      (rawLiterals (f:=f) bs K).value.length≤mass K := by
  let a := fun w : Word A =>
    (⟨if h : w=1 then [] else [dataLiteral (f:=f) bs.toFinset ⟨w,h⟩],w.length+2⟩ :
      Work (List (TaggedRule bs.toFinset f)))
  obtain ⟨hs,hl⟩ := flatMap_bounds a K (mass K+2) 1 (fun w hw => by
    refine ⟨Nat.add_le_add_right (member_length_le_mass hw) 2,?_⟩
    change (if h : w=1 then [] else [dataLiteral (f:=f) bs.toFinset ⟨w,h⟩]).length≤1
    split <;> simp)
  have hK := mass_length K
  rw [Nat.mul_one] at hl
  exact ⟨hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hK) 1),hl.trans hK⟩

def singletonName (x : PosWord A) : P13.Tuple A 1 := fun _ => x

def wordStarts (red : Word A→Work (Word A)) (K : List (Word A)) (hf : 0<f) :
    Work (List (TaggedRule bs.toFinset f)) :=
  let ps := positivePool bs
  let build := fun x : {x : PosWord A // x∈ps.value} =>
    let chk := observed red K x.val.val
    let hx := List.mem_toFinset.mpr ((positivePool_mem bs x.val).mp x.property)
    ⟨if chk.value then [startLink bs.toFinset hf (singletonName x.val) (fun _ => hx)] else [],
      chk.steps+2⟩
  let hits := P11.WordWork.flatMap build ps.value.attach
  ⟨hits.value,ps.steps+ps.value.length+hits.steps+2⟩

theorem wordStarts_mem (red : Word A→Work (Word A)) (K : List (Word A)) (hf : 0<f)
    (q : TaggedRule bs.toFinset f) :
    q∈(wordStarts bs red K hf).value ↔
      q∈startTable bs.toFinset (fun w => (red w).value) K.toFinset hf := by
  unfold wordStarts startTable
  simp only [flatMap_value,List.mem_flatMap]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x,_,hq⟩
    have hx := List.mem_toFinset.mpr ((positivePool_mem bs x.val).mp x.property)
    by_cases h : (observed red K x.val.val).value=true
    · have h' := (observed_exact red K x.val.val).mp h
      simp only [h,if_true,List.mem_singleton] at hq
      let v := singletonName x.val
      have hV : v∈(tuples bs.toFinset 1).filter
        (fun y => (red (y 0).val).value∈K.toFinset) :=
        Finset.mem_filter.mpr ⟨(tuple_exact bs.toFinset v).mpr (fun _ => hx),List.mem_toFinset.mpr h'⟩
      exact ⟨⟨v,hV⟩,Finset.mem_attach _ _,hq.symm⟩
    · simp [h] at hq
  · rintro ⟨⟨v,hv⟩,_,rfl⟩
    obtain ⟨hV,hK⟩ := Finset.mem_filter.mp hv
    have hPos : v 0∈(positivePool bs).value :=
      (positivePool_mem bs (v 0)).mpr (List.mem_toFinset.mp ((tuple_exact _ _).mp hV 0))
    refine ⟨⟨v 0,hPos⟩,List.mem_attach _ _,?_⟩
    have h := (observed_exact red K (v 0).val).mpr (List.mem_toFinset.mp hK)
    simp only [h,if_true,List.mem_singleton]
    have hEq : singletonName (v 0)=v := funext (fun i => congrArg v (Subsingleton.elim 0 i))
    let Z := {z : P13.Tuple A 1 // ∀ i,(z i).val∈bs.toFinset}
    let mk (z : Z) : TaggedRule bs.toFinset f :=
      startLink bs.toFinset hf z.val z.property
    let a : Z := ⟨v,(tuple_exact _ _).mp hV⟩
    let b : Z := ⟨singletonName (v 0),fun _ => List.mem_toFinset.mpr ((positivePool_mem bs _).mp hPos)⟩
    change mk a=mk b
    exact congrArg mk (Subtype.ext hEq.symm)

def startsBudget (B D N : ℕ) := 4+4*B+B*(N+6+D*(D+2))

theorem wordStarts_bounds (red : Word A→Work (Word A)) (K : List (Word A)) (hf : 0<f) (B M N : ℕ)
    (hB : bs.length≤B) (hM : ∀ w∈bs,w.length≤M)
    (hN : ∀ w,w.length≤M → (red w).steps≤N) :
    (wordStarts bs red K hf).steps≤startsBudget B (mass K) N ∧
      (wordStarts bs red K hf).value.length≤B := by
  let ps := positivePool bs
  let build := fun x : {x : PosWord A // x∈ps.value} =>
    let chk := observed red K x.val.val
    let hx := List.mem_toFinset.mpr ((positivePool_mem bs x.val).mp x.property)
    (⟨if chk.value then [startLink bs.toFinset hf (singletonName x.val) (fun _ => hx)] else [],
      chk.steps+2⟩ : Work (List (TaggedRule bs.toFinset f)))
  obtain ⟨hpS,hpL⟩ := positivePool_bounds bs
  have hx : ps.value.attach.length≤B := by simpa [ps] using hpL.trans hB
  have hC (x : {x : PosWord A // x∈ps.value}) :
      (build x).steps≤N+4+mass K*(mass K+2) ∧ (build x).value.length≤1 := by
    have ho := observed_steps red K x.val.val
    have hn := hN x.val.val (hM _ ((positivePool_mem bs x.val).mp x.property))
    refine ⟨?_,?_⟩
    · change (observed red K x.val.val).steps+2≤_
      omega
    · unfold build
      by_cases h : (observed red K x.val.val).value=true <;> simp [h]
  obtain ⟨hs,hl⟩ := flatMap_bounds build ps.value.attach _ 1 (fun x _ => hC x)
  rw [Nat.mul_one] at hl
  refine ⟨?_,hl.trans hx⟩
  have hm := Nat.mul_le_mul_right (N+6+mass K*(mass K+2)) hx
  have hf' : N+4+mass K*(mass K+2)+1+1=N+6+mass K*(mass K+2) := by omega
  rw [hf'] at hs
  change ps.steps≤_ at hpS
  have hp : ps.value.length≤B := hpL.trans hB
  change ps.steps+ps.value.length+(P11.WordWork.flatMap build ps.value.attach).steps+2≤_
  unfold startsBudget
  omega

def compiledRaw (s : PosWord A→ₙ* S) (red : Word A→Work (Word A)) (K : List (Word A))
    (hf : 0<f) (rows : RowProgram A f) (R : ℕ) :
    Work (List (TaggedRule bs.toFinset f)) :=
  let tr := testedRoster s red bs K rows R
  let lit := rawLiterals bs K
  let st := wordStarts bs red K hf
  ⟨(tr.value++lit.value)++st.value,
    tr.steps+lit.steps+st.steps+2*tr.value.length+lit.value.length+2⟩

theorem compiledRaw_exact (s : PosWord A→ₙ* S) (red : Word A→Work (Word A)) (K : List (Word A))
    (hf : 0<f) (rows : RowProgram A f) (M : RowSource A f)
    (hM : ∀ r src dst (p : Operation A r src dst),p∈(rows r src dst).value ↔ p.val.body∈M r src dst)
    (R : ℕ) (q : TaggedRule bs.toFinset f) :
    q∈(compiledRaw bs s red K hf rows R).value ↔
      q∈compiledTable bs.toFinset s (fun w => (red w).value) K.toFinset hf M R := by
  unfold compiledRaw compiledTable
  simp only [List.mem_append,Finset.mem_union,testedRoster_exact s red bs K rows M hM,
    rawLiterals_mem,wordStarts_mem]

def compiledRawBudget (R U V B D N : ℕ) :=
  rosterBudget R U V+1+D*(D+4)+startsBudget B D N+2*((R+1)*V)+D+2

theorem compiledRaw_bounds (s : PosWord A→ₙ* S) (red : Word A→Work (Word A)) (K : List (Word A))
    (hf : 0<f) (rows : RowProgram A f) (R U V B M N : ℕ)
    (hR : ∀ r≤R,(fromRank s red bs K rows r).steps≤U ∧
      (fromRank s red bs K rows r).value.length≤V)
    (hB : bs.length≤B) (hM : ∀ w∈bs,w.length≤M)
    (hN : ∀ w,w.length≤M → (red w).steps≤N) :
    (compiledRaw bs s red K hf rows R).steps≤compiledRawBudget R U V B (mass K) N ∧
      (compiledRaw bs s red K hf rows R).value.length≤(R+1)*V+mass K+B := by
  obtain ⟨hTS,hTL⟩ := testedRoster_bounds s red bs K rows R U V hR
  obtain ⟨hLS,hLL⟩ := rawLiterals_bounds (f:=f) bs K
  obtain ⟨hSS,hSL⟩ := wordStarts_bounds bs red K hf B M N hB hM hN
  constructor
  · unfold compiledRaw compiledRawBudget
    dsimp only
    have hM' := Nat.mul_le_mul_left 2 hTL
    omega
  · unfold compiledRaw
    simp only [List.length_append]
    exact Nat.add_le_add (Nat.add_le_add hTL hLL) hSL

end P13.MCFG.TupleLearning.NativeLearner.Metered
