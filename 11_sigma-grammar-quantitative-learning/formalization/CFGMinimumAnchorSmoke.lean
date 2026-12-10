import P11.MinimumFrontier
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

open P11.FixedTyping
open scoped BigOperators

namespace MinimumAnchorSmoke

abbrev H := Equiv.Perm (Fin 3)

def swap01 : H := Equiv.swap 0 1
def swap12 : H := Equiv.swap 1 2
example : swap01 * swap12 ≠ swap12 * swap01 := by decide

def sandwich (i j : Bool) : H := if i && j then swap01 else 1

def Rees : Type := Bool × H × Bool

instance : Finite Rees := inferInstanceAs (Finite (Bool × H × Bool))

instance : Semigroup Rees where
  mul x y := (x.1,x.2.1*sandwich x.2.2 y.1*y.2.1,y.2.2)
  mul_assoc x y z := by
    change (x.1,(x.2.1*sandwich x.2.2 y.1*y.2.1)*sandwich y.2.2 z.1*z.2.1,z.2.2) =
      (x.1,x.2.1*sandwich x.2.2 y.1*(y.2.1*sandwich y.2.2 z.1*z.2.1),z.2.2)
    simp only [mul_assoc]

def k0 : Rees := (false,1,false)
def k1 : Rees := (true,swap12,true)

-- A genuine sandwich matrix and noncommutative multiplication.
example : k0*k1 ≠ k1*k0 := fun h => Bool.noConfusion (congrArg (fun z : Rees => z.1) h)
example : sandwich true true ≠ sandwich true false := by decide

def ideal : MinimalIdeal Rees where
  carrier := Set.univ
  nonempty := ⟨k0,Set.mem_univ _⟩
  mul_mem_left := fun _ => Set.mem_univ _
  mul_mem_right := fun _ => Set.mem_univ _
  least I hI hleft hright _ _ := by
    obtain ⟨y,hy⟩ := hI
    rename_i x _
    let z : Rees := (x.1,x.2.1 * (sandwich false y.1 * y.2.1 * sandwich y.2.2 false)⁻¹,false)
    let t : Rees := (false,1,x.2.2)
    have h : z*y*t=x := by
      let A := sandwich false y.1
      let B := sandwich y.2.2 false
      have e : (x.2.1 * (A*y.2.1*B)⁻¹ * A * y.2.1)*B*1=x.2.1 := by
        calc
          _ = x.2.1 * ((A*y.2.1*B)⁻¹ * (A*y.2.1*B)) := by simp only [mul_one,mul_assoc]
          _ = _ := by rw [inv_mul_cancel,mul_one]
      exact Prod.ext rfl (Prod.ext e rfl)
    exact h ▸ hright (y:=t) (hleft (x:=z) hy)

-- Anchor columns change from k0 to k1, and the two gap values differ.
def sample : MinimumAnchorSplice.Step Rees := ⟨(k0 : WithOne Rees),(k1 : WithOne Rees),k1⟩

example :
    let xs := List.replicate ((Nat.card ideal.carrier)^2) sample
    ∃ l m r, xs=l++m++r ∧ m≠[] ∧
      MinimumAnchorSplice.anchored k0 l false*(MinimumAnchorSplice.values m true).prod*
        (MinimumAnchorSplice.values r false).prod=MinimumAnchorSplice.anchored k0 xs false :=
  MinimumAnchorSplice.exists_neutral_interval ideal (Set.mem_univ k0) _
    (fun _ _ => Set.mem_univ _) (by simp)

-- Negative control: outside the minimum ideal left recovery can fail.
example : ¬ ∃ x : Bool, (x && (false && true))=true := by decide

open BinaryCFG LiteralExtension MinimumAnchorWords

def g : BinaryCFG Unit Bool where
  initial := Set.univ
  terminal := fun _ _ => True
  single := fun _ _ => False
  pair := fun _ _ _ => True

def noRules : Rules Unit Bool := fun _ _ => False

def leaf (b : Bool) : Deriv g noRules () := .leaf (a:=b) trivial

def orig : Deriv g noRules () :=
  .fork (Y:=()) (Z:=()) trivial (.fork (Y:=()) (Z:=()) trivial (leaf false) (leaf false)) (leaf false)

def short : Deriv.Short g noRules 1 := fun {X} _ =>
  match X with | () => ⟨leaf true,le_rfl⟩

-- Mark the two-letter left child, keep the right sibling unchanged,
-- and replay the exact replacement at the same grammar label.
example : ∃ q : Deriv g noRules (), q.yield=[true,false] := by
  have h : List.Forall₂ Fragment.accepts (orig.frontier short 1) [[true],[false]] :=
    .cons (Or.inr rfl) (.cons rfl .nil)
  exact orig.frontier_replay short 1 h

end MinimumAnchorSmoke
