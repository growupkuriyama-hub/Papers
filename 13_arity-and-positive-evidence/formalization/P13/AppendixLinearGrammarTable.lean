import P13.AppendixLinearMarkers
import P11.GeneralCFG
import Mathlib.Algebra.BigOperators.Pi

/-! The exact six families of productions in Proposition A.2. -/
namespace P13.AppendixLinear
open P11.FixedTyping
open scoped BigOperators
variable {A : Type*} [DecidableEq A]

abbrev NT (q k : ℕ) := Fin (q+1) ⊕ Fin (q+1) ⊕ Fin (k+1)
abbrev FamilyRule (q k : ℕ) := Fin (q+1) ⊕ Fin q ⊕ Unit ⊕ Fin q ⊕ Unit ⊕ Fin k
def top (n : ℕ) : Fin (n+1) := ⟨n,Nat.lt_succ_self _⟩

def aLabel {k q : ℕ} (j : Fin (q+1)) : NT q k := .inl j
def hLabel {k q : ℕ} (j : Fin (q+1)) : NT q k := .inr (.inl j)
def cLabel {k q : ℕ} (j : Fin (k+1)) : NT q k := .inr (.inr j)

def row (a d : A) {q k : ℕ} : FamilyRule q k → NT q k × List (A⊕NT q k)
  | .inl j => (aLabel j,[.inl d,.inr (hLabel j),.inl d])
  | .inr (.inl j) => (aLabel j.succ,[.inl a,.inr (aLabel j.castSucc),.inl a])
  | .inr (.inr (.inl _)) => (hLabel 0,[.inr (cLabel (top k))])
  | .inr (.inr (.inr (.inl j))) => (hLabel j.succ,[.inl a,.inr (hLabel j.castSucc),.inl a])
  | .inr (.inr (.inr (.inr (.inl _)))) => (cLabel 0,[.inl a])
  | .inr (.inr (.inr (.inr (.inr j)))) => (cLabel j.succ,[.inr (cLabel j.castSucc),.inr (cLabel j.castSucc)])

def linearGrammar (a d : A) (q k : ℕ) : GeneralCFG (NT q k) A :=
  ⟨{aLabel (top q)},(Finset.univ : Finset (FamilyRule q k)).image (row a d)⟩

theorem legal_row (a d : A) {q k : ℕ} (j : FamilyRule q k) :
    row a d j ∈ (linearGrammar a d q k).rules :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem rules_covered (a d : A) {q k : ℕ} {p : NT q k × List (A⊕NT q k)}
    (hp : p∈(linearGrammar a d q k).rules) :
    ∃ j : FamilyRule q k,row a d j=p := by
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hp
  exact ⟨j,hj⟩

omit [DecidableEq A] in
theorem row_inj {a d : A} (hne : a≠d) (q k : ℕ) : Function.Injective (row a d (q:=q) (k:=k)) := by
  intro x y h
  rcases x with (x|(x|(x|(x|(x|x))))) <;>
    rcases y with (y|(y|(y|(y|(y|y))))) <;>
    simp [row,aLabel,hLabel,cLabel,hne,Ne.symm hne] at h ⊢
  all_goals exact h

def arity {T : Type*} : List (A⊕T)→ℕ
  | [] => 0
  | Sum.inl _ :: xs => arity xs
  | Sum.inr _ :: xs => 1+arity xs

def rowSize {q k : ℕ} (p : NT q k × List (A⊕NT q k)) : ℕ :=
  1+arity p.2+p.2.length

def size (a d : A) (q k : ℕ) : ℕ :=
  Fintype.card (NT q k)+∑ r∈(linearGrammar a d q k).rules,rowSize r

theorem rank_two (a d : A) {q k : ℕ} {p : NT q k × List (A⊕NT q k)}
    (h : p∈(linearGrammar a d q k).rules) : arity p.2≤2 ∧ p.2≠[] := by
  obtain ⟨r,rfl⟩ := rules_covered a d h
  rcases r with (j|(j|(j|(j|(j|j))))) <;> simp [row,arity]

omit [DecidableEq A] in
private theorem sum_row (a d : A) (q k : ℕ) :
    ∑ j : FamilyRule q k,rowSize (row a d j)=15*q+5*k+10 := by
  simp [FamilyRule,Fintype.sum_sum_type,rowSize,row,arity]
  omega

theorem exact_size {a d : A} (hne : a≠d) (q k : ℕ) :
    size a d q k=17*q+6*k+13 := by
  unfold size linearGrammar
  rw [Finset.sum_image (row_inj hne q k).injOn,sum_row]
  simp [NT]
  omega

theorem linear_bound {a d : A} (hne : a≠d) {q k : ℕ} (hk : k≤q) :
    size a d q k≤23*(q+1) := by rw [exact_size hne]; omega

end P13.AppendixLinear
