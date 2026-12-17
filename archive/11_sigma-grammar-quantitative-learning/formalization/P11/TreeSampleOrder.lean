import P11.GrammarAddressCover
import Mathlib.Data.List.Lex
import Mathlib.Data.Nat.Pairing

namespace P11.GroundTrees

mutual
  /-- Postorder code. The token stores the terminal label and child count. -/
  def sampleCode : Tree → List Nat
    | .node f ts => forestCode ts ++ [Nat.pair f ts.length]
  def forestCode : List Tree → List Nat
    | [] => []
    | t::ts => sampleCode t ++ forestCode ts
end

private def readToken (stack : List Tree) (n : Nat) : List Tree :=
  let (f,a) := Nat.unpair n
  Tree.node f (stack.take a).reverse :: stack.drop a

mutual
  theorem read_sampleCode : ∀ t : Tree, ∀ stack,
      (sampleCode t).foldl readToken stack = t :: stack
    | .node f ts, stack => by
      rw [sampleCode,List.foldl_append,read_forestCode ts stack]
      simp [readToken,Nat.unpair_pair]
  theorem read_forestCode : ∀ ts : List Tree, ∀ stack,
      (forestCode ts).foldl readToken stack = ts.reverse ++ stack
    | [], _ => rfl
    | t::ts, stack => by
      rw [forestCode,List.foldl_append,read_sampleCode t stack,read_forestCode ts]
      simp [List.reverse_cons,List.append_assoc]
end

theorem sampleCode_injective : Function.Injective sampleCode := by
  intro x y h
  have eq := congrArg (fun l : List Nat => l.foldl readToken []) h
  simpa only [read_sampleCode,List.cons.injEq,and_true] using eq

mutual
  theorem sampleCode_length : ∀ t : Tree, (sampleCode t).length = nodeCount t
    | .node f ts => by simp [sampleCode,nodeCount,forestCode_length ts,Nat.add_comm]
  theorem forestCode_length : ∀ ts : List Tree, (forestCode ts).length = forestCount ts
    | [] => rfl
    | t::ts => by simp [forestCode,forestCount,sampleCode_length t,forestCode_length ts]
end

namespace MarkerDecoder

/-- The order is over expanded trees, not function values, and is used
    only to produce a computable permutation-invariant list of samples. -/
def sampleLE {j : Nat} (x y : RankValue j) : Prop :=
  sampleCode x.val ≤ sampleCode y.val

instance {j : Nat} : DecidableRel (@sampleLE j) :=
  fun x y => inferInstanceAs (Decidable (sampleCode x.val ≤ sampleCode y.val))

instance {j : Nat} : IsTrans (RankValue j) sampleLE where
  trans _ _ _ := le_trans

instance {j : Nat} : IsAntisymm (RankValue j) sampleLE where
  antisymm _ _ h g := Subtype.ext (sampleCode_injective (le_antisymm h g))

instance {j : Nat} : IsTotal (RankValue j) sampleLE where
  total x y := le_total (sampleCode x.val) (sampleCode y.val)

end MarkerDecoder
end P11.GroundTrees
