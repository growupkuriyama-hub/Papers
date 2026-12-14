import P13.MeteredCompilerRows

/-! Exact executable implementation of the ordinary row source.
The alphabet is the explicit literal-block pool plus the indexed
variable addresses. Some block codes give identical rows; duplicates
are dealt with once at the final tagged-rule stage. -/
namespace P13.MCFG.MeteredCompilerRows

open P11.FixedTyping P11.WordWork BlockTemplateSearch
open scoped BigOperators
variable {A : Type*} [DecidableEq A] {r d : ℕ} {fan : Fin r→ℕ}

local instance meteredOrdRowsWordEq : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

theorem allVariables (v : Var fan) : v∈enumerate fan := by
  obtain ⟨j,k⟩ := v
  exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,
    List.mem_ofFn.mpr ⟨k,rfl⟩⟩

theorem variables_length : (enumerate fan).length=∑ i,fan i := by
  simp only [enumerate,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,List.length_ofFn]

variable (B : Finset (Word A))

def blockAlphabet (bs : List (↑B : Set (Word A))) : List (BlockToken B fan) :=
  bs.map Sum.inl++(enumerate fan).map Sum.inr

omit [DecidableEq A] in
theorem blockAlphabet_full (bs : List (↑B : Set (Word A))) (hb : ∀ b,b∈bs) (a : BlockToken B fan) :
    a∈blockAlphabet B bs := by
  cases a with
  | inl b => exact List.mem_append_left _ (List.mem_map_of_mem (hb b))
  | inr v => exact List.mem_append_right _ (List.mem_map_of_mem (allVariables v))

def expandBlock : BlockToken B fan→Work (List (Symbol A fan))
  | .inl w => ⟨w.val.toList.map Sum.inl,w.val.length+1⟩
  | .inr v => ⟨[.inr v],1⟩

omit [DecidableEq A] in
theorem expandBlock_flat (u : List (BlockToken B fan)) :
    u.flatMap (fun a => (expandBlock B a).value)=spread u := by
  induction u with
  | nil => rfl
  | cons a u ih => cases a <;> simp [expandBlock,spread] at ih ⊢ <;> rw [ih]

def ordinaryRows (bs : List (↑B : Set (Word A))) (cap : ℕ) :
    Work (List (Good (A:=A) (d:=d) (fan:=fan))) :=
  let al := blockAlphabet (fan:=fan) B bs
  let q := generate al cap (expandBlock B)
  ⟨q.value,q.steps+2*al.length+r+2⟩

theorem ordinaryRows_exact (bs : List (↑B : Set (Word A))) (hb : ∀ b,b∈bs)
    (cap : ℕ) (q : Good (A:=A) (d:=d) (fan:=fan)) :
    q∈(ordinaryRows B bs cap).value ↔ q.val.body∈BlockTemplateSearch.rowTable B cap := by
  change q∈(generate (d:=d) (blockAlphabet B bs) cap (expandBlock B)).value ↔ _
  rw [generate_mem,BlockTemplateSearch.rowTable,Finset.mem_filter,TemplateValidation.validate_complete]
  constructor
  · rintro ⟨cd,hC,hR⟩
    refine ⟨Finset.mem_image.mpr ⟨cd,(codeTable_spec B cap cd).mpr (fun i => (hC i).1),?_⟩,rfl⟩
    funext i
    rw [←expandBlock_flat B]
    exact hR i
  · rintro ⟨h,_⟩
    obtain ⟨cd,hC,he⟩ := Finset.mem_image.mp h
    exact ⟨cd,fun i => ⟨(codeTable_spec B cap cd).mp hC i,fun a _ => blockAlphabet_full B bs hb a⟩,
      fun i => (expandBlock_flat B (cd i)).trans (congrFun he i)⟩

def ordinaryRowsBudget (d r F b M cap : ℕ) :=
  generateBudget (b+r*F) d r cap F (M+1) (M+1)+2*(b+r*F)+r+2

omit [DecidableEq A] in
theorem ordinaryRows_steps (bs : List (↑B : Set (Word A))) (F b M cap : ℕ)
    (hF : ∀ j,fan j≤F) (hb : bs.length≤b) (hM : ∀ w∈bs,w.val.length≤M) :
    (ordinaryRows (d:=d) (fan:=fan) B bs cap).steps≤ordinaryRowsBudget d r F b M cap ∧
      (ordinaryRows (d:=d) (fan:=fan) B bs cap).value.length≤((b+r*F+1)^cap)^d := by
  let al := blockAlphabet (fan:=fan) B bs
  have hV : (enumerate fan).length≤r*F := by
    rw [variables_length]
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈(Finset.univ : Finset (Fin r))) => hF i)
    simpa using h
  have ha : al.length≤b+r*F := by
    simp only [al,blockAlphabet,List.length_append,List.length_map]
    exact Nat.add_le_add hb hV
  have hExp (t : BlockToken B fan) (ht : t∈al) :
      (expandBlock B t).steps≤M+1 ∧ (expandBlock B t).value.length≤M+1 := by
    cases t with
    | inl w =>
      have hm : w∈bs := by simpa [al,blockAlphabet] using ht
      refine ⟨Nat.add_le_add_right (hM w hm) 1,?_⟩
      simpa [expandBlock] using (hM w hm).trans (Nat.le_succ M)
    | inr v => simp [expandBlock]
  obtain ⟨hS,hN⟩ := generate_steps (d:=d) al (b+r*F) cap F (M+1) (M+1) (expandBlock B) ha hExp hF
  refine ⟨?_,hN⟩
  unfold ordinaryRowsBudget
  change (generate (d:=d) al cap (expandBlock B)).steps+2*al.length+r+2≤_
  have hQ := Nat.mul_le_mul_left 2 ha
  omega

end P13.MCFG.MeteredCompilerRows
