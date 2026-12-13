import P11.GeneralCFG

/-! The lower bound uses rank at most two in the original strip of
literal right-hand sides. The padded start has just one child. -/
namespace P13.Lower
open P11.FixedTyping

def rhsRank {A N : Type*} : List (A⊕N)→ℕ
  | [] => 0
  | .inl _::xs => rhsRank xs
  | .inr _::xs => 1+rhsRank xs

def RankAtMost {A N : Type*} (G : GeneralCFG N A) (k : ℕ) : Prop :=
  ∀ r∈G.rules, rhsRank r.2 ≤ k

@[simp] theorem rhsRank_append {A N : Type*} (p q : List (A⊕N)) :
    rhsRank (p++q)=rhsRank p+rhsRank q := by
  induction p with
  | nil => simp [rhsRank]
  | cons x ps ih => cases x <;> simp [rhsRank,ih,Nat.add_assoc]

@[simp] theorem rhsRank_lit {A N : Type*} (w : List A) :
    rhsRank (w.map (Sum.inl : A→A⊕N))=0 := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa only [List.map_cons,rhsRank] using ih

@[simp] theorem rhsRank_children {A N Y : Type*} (w : List Y) (f : Y→N) :
    rhsRank (w.map (fun x => Sum.inr (f x) : Y→A⊕N))=w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => simp only [List.map_cons,rhsRank,ih,List.length_cons,Nat.add_comm]

@[simp] theorem rhsRank_map {A N N' : Type*} (w : List (A⊕N)) (f : N→N') :
    rhsRank (w.map (Sum.map id f))=rhsRank w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | inl a => exact ih
    | inr x => exact congrArg (1+·) ih

end P13.Lower
