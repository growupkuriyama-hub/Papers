import KuriyamaMathlib.Learning.ExtendedQueryRepresentatives

/-! WoLLIC 2023, sections 3 and 3.2: the extended regular
operations, their arities, the asymmetric guard condition, and
the bound on occurrences of operation symbols. Constants count
as zero-ary operations, not query atoms. -/
namespace KuriyamaMathlib
universe u
variable {α : Type u}

inductive ExtendedOp (α : Type u) where
  | inter | union | compl | empty | eps | letter (a : α) | concat | star

inductive ExtendedExpr (α : Type u) where
  | atom (c : Context α)
  | inter (x y : ExtendedExpr α)
  | union (x y : ExtendedExpr α)
  | compl (x : ExtendedExpr α)
  | empty
  | eps
  | letter (a : α)
  | concat (x y : ExtendedExpr α)
  | star (x : ExtendedExpr α)

namespace ExtendedExpr

def opCount : ExtendedExpr α → Nat
  | .atom _ => 0
  | .inter x y | .union x y | .concat x y => 1 + opCount x + opCount y
  | .compl x | .star x => 1 + opCount x
  | .empty | .eps | .letter _ => 1

def uses (Q : Set (Context α)) (Γ : Set (ExtendedOp α)) : ExtendedExpr α → Prop
  | .atom c => c∈Q
  | .inter x y => ExtendedOp.inter∈Γ ∧ uses Q Γ x ∧ uses Q Γ y
  | .union x y => ExtendedOp.union∈Γ ∧ uses Q Γ x ∧ uses Q Γ y
  | .concat x y => ExtendedOp.concat∈Γ ∧ uses Q Γ x ∧ uses Q Γ y
  | .compl x => ExtendedOp.compl∈Γ ∧ uses Q Γ x
  | .star x => ExtendedOp.star∈Γ ∧ uses Q Γ x
  | .empty => ExtendedOp.empty∈Γ
  | .eps => ExtendedOp.eps∈Γ
  | .letter a => ExtendedOp.letter a∈Γ

/-- The guard follows the *left* operand of intersection, as in
Kanazawa's syntactic definition, not either operand. -/
def guarded : ExtendedExpr α → Prop
  | .atom _ => True
  | .inter x _ => guarded x
  | .union x y => guarded x ∧ guarded y
  | _ => False

def denote (L : Set (Word α)) : ExtendedExpr α → Set (Word α)
  | .atom c => contextQuotient L c
  | .inter x y => denote L x ∩ denote L y
  | .union x y => denote L x ∪ denote L y
  | .compl x => (denote L x)ᶜ
  | .empty => ∅
  | .eps => {[]}
  | .letter a => {[a]}
  | .concat x y => wordProduct (denote L x) (denote L y)
  | .star x => {w | ∃ ws : List (Word α), (∀ v ∈ ws, v∈denote L x) ∧ w=ws.flatten}

def labels (Q : Set (Context α)) (Γ : Set (ExtendedOp α)) (k : Nat) :
    Set (ExtendedExpr α) :=
  {x | guarded x ∧ uses Q Γ x ∧ opCount x ≤ k}

theorem atom_mem_labels (Q : Set (Context α)) (Γ : Set (ExtendedOp α))
    (k : Nat) (c : Context α) (hc : c∈Q) : atom c∈labels Q Γ k :=
  ⟨trivial,hc,Nat.zero_le _⟩

theorem atom_mem_labels_iff (Q : Set (Context α)) (Γ : Set (ExtendedOp α))
    (k : Nat) (c : Context α) : atom c∈labels Q Γ k ↔ c∈Q := by
  constructor
  · exact fun h => h.2.1
  · exact atom_mem_labels Q Γ k c

theorem guarded_subset_factors (L : Set (Word α)) (x : ExtendedExpr α)
    (h : guarded x) : denote L x ⊆ FactorsOf L := by
  induction x with
  | atom c => exact contextQuotient_subset_factors L c
  | inter x y ihx ihy => exact fun _ hw => ihx h hw.1
  | union x y ihx ihy =>
    intro w hw
    exact hw.elim (fun hx => ihx h.1 hx) (fun hy => ihy h.2 hy)
  | compl x ih => exact False.elim h
  | empty => exact False.elim h
  | eps => exact False.elim h
  | letter a => exact False.elim h
  | concat x y ihx ihy => exact False.elim h
  | star x ih => exact False.elim h

theorem empty_context_atom_denote (L : Set (Word α)) :
    denote L (atom ([],[]))=L := by
  ext w
  simp [denote,contextQuotient,exemplars]

/-- A normalized representative for each quotient gives an actual
zero-operation nonterminal in the enumerated label set. -/
theorem stable_atom_exact (L : Set (Word α)) (J : Set (Context α))
    (T : Nat → Set (Word α)) (lt : Context α → Context α → Prop)
    (hWF : WellFounded lt) (i k : Nat) (Γ : Set (ExtendedOp α))
    (hstable : ∀ j ≥ i, labels (queryRepresentatives L J (T j) lt) Γ k =
      labels (queryRepresentatives L J (T i) lt) Γ k)
    (hcover : ∃ j ≥ i, FactorsOf L ⊆ T j)
    (c : Context α) (hc : c∈J) :
    ∃ x ∈ labels (queryRepresentatives L J (T i) lt) Γ k,
      denote L x=contextQuotient L c := by
  obtain ⟨j,hj,hT⟩ := hcover
  obtain ⟨d,hd,he⟩ := queryRepresentative_exists L (T j) J lt hWF c hc
  have hm := atom_mem_labels _ Γ k d hd
  rw [hstable j hj] at hm
  rw [quotientTest_full_of_covers L _ hT d,quotientTest_full_of_covers L _ hT c] at he
  exact ⟨atom d,hm,he⟩

end ExtendedExpr
end KuriyamaMathlib
