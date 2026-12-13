import P13.OrdinaryTuplePool
import P13.ReducedTupleSearch
import P13.MCFGTemplateEquality

/-! The full finite test catalogue combines the local row/name
tables across ranks and sorts. Construction of a native start
grammar is a separate step: this module records tested rules. -/
namespace P13.MCFG.TupleLearning.Candidates
open P11.FixedTyping

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f : ℕ}

local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff
local instance : DecidableEq (PosWord A) :=
  inferInstanceAs (DecidableEq {w : Word A // w≠1})
local instance {n d : ℕ} {arity : Fin n→ℕ} : DecidableEq (Rule A d arity) :=
  ruleDecidableEq

abbrev Case (A : Type*) (f : ℕ) :=
  (r : ℕ) × (src : Fin r→Fin f) × (dst : Fin f) ×
  (Operation A r src dst × RuleNames (A:=A) (src:=src) (dst:=dst))

local instance {r : ℕ} {src : Fin r→Fin f} {dst : Fin f} :
    DecidableEq (RuleNames (A:=A) (src:=src) (dst:=dst)) :=
  inferInstanceAs (DecidableEq (Objects A f dst × ((i : Fin r)→Objects A f (src i))))

local instance {r : ℕ} {src : Fin r→Fin f} {dst : Fin f} :
    DecidableEq (Operation A r src dst) :=
  inferInstanceAs (DecidableEq {p : Rule A (dst.val+1) (fun j => (src j).val+1) //
    p.Ordered ∧ p.NonAdjacent})

local instance : DecidableEq (Case A f) :=
  inferInstanceAs (DecidableEq ((r : ℕ) × (src : Fin r→Fin f) × (dst : Fin f) ×
    (Operation A r src dst × RuleNames (A:=A) (src:=src) (dst:=dst))))

variable (B : Finset (Word A)) (s : PosWord A →ₙ* S) (c : Word A→Word A) (K : Finset (Word A))

abbrev RowSource (A : Type*) (f : ℕ) :=
  (r : ℕ) → (src : Fin r→Fin f) → (dst : Fin f) →
    Finset (Fin (dst.val+1)→List (Symbol A (fun j => (src j).val+1)))

def oneCase {r : ℕ} {src : Fin r→Fin f} {dst : Fin f}
    (rows : Fin (dst.val+1)→List (Symbol A (fun j => (src j).val+1))) : Finset (Case A f) :=
  match TemplateValidation.validate rows with
  | none => ∅
  | some p => (namesTable B s c K p).image (fun x =>
      ⟨r,src,dst,(p,x)⟩)

def oneSort (M : RowSource A f) (r : ℕ) (src : Fin r→Fin f) (dst : Fin f) : Finset (Case A f) :=
  (M r src dst).biUnion (oneCase B s c K (dst:=dst))

def oneRank (M : RowSource A f) (r : ℕ) : Finset (Case A f) :=
  (Finset.univ : Finset ((Fin r→Fin f)×Fin f)).biUnion (fun p => oneSort B s c K M r p.1 p.2)

def catalogue (M : RowSource A f) (R : ℕ) : Finset (Case A f) :=
  (Finset.range (R+1)).biUnion (oneRank B s c K M)

theorem catalogue_complete (M : RowSource A f) (R : ℕ) {r : ℕ} (hr : r≤R)
    {src : Fin r→Fin f} {dst : Fin f} (p : Operation A r src dst)
    (hp : p.val.body∈M r src dst) (nm : RuleNames (A:=A) (src:=src) (dst:=dst))
    (hm : nm∈namesTable B s c K p) :
    (⟨r,src,dst,(p,nm)⟩ : Case A f)∈catalogue B s c K M R := by
  apply Finset.mem_biUnion.mpr
  refine ⟨r,Finset.mem_range.mpr (by omega),?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨(src,dst),Finset.mem_univ _,?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨p.val.body,hp,?_⟩
  rw [oneCase,TemplateValidation.validate_complete]
  exact Finset.mem_image_of_mem _ hm

theorem catalogue_sound (M : RowSource A f) (R : ℕ) (a : Case A f)
    (ha : a∈catalogue B s c K M R) :
    a.1≤R ∧ a.2.2.2.1.val.body∈M a.1 a.2.1 a.2.2.1 ∧
      a.2.2.2.2∈namesTable B s c K a.2.2.2.1 := by
  obtain ⟨r,hr,hF⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨⟨src,dst⟩,_,hs⟩ := Finset.mem_biUnion.mp hF
  obtain ⟨rows,hRows,hW⟩ := Finset.mem_biUnion.mp hs
  unfold oneCase at hW
  split at hW
  · simp at hW
  · rename_i p hp
    obtain ⟨z,hZ,rfl⟩ := Finset.mem_image.mp hW
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hr),
      (TemplateValidation.validate_sound hp).symm ▸ hRows,hZ⟩

end P13.MCFG.TupleLearning.Candidates
