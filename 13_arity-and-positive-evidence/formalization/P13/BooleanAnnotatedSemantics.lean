import P13.IndependentGoodMCFGLowerBound
import P13.BooleanDecoratedRuns
import P13.MCFGDecoratedGrammar
import P13.MCFGAlphabetWeight

/-! Every accepting block run of a word in the original native
language lifts to a decorated original parse, and conversely.
Letter erasure and the individual block emissions are independent. -/
namespace P13.BooleanComparison
open P11.FixedTyping P13.MCFG P13.Lower
open P13.MCFG.ErasedPath

variable {A N : Type*} {n : ℕ} (u : Fin n→PosWord A) (G : CountedMCFG A N)

def boundaryPair (p q : Fin (n+1)) (_ : Fin (G.grammar.fan G.start)) :
    BlockState u × BlockState u :=
  (.boundary p,.boundary q)

def root : Fin (G.grammar.fan G.start) := Fin.cast G.rootFan.symm 0

theorem root_only (j : Fin (G.grammar.fan G.start)) : j=root G := by
  have hi : j.val < 1 := j.isLt.trans_le G.rootFan.le
  apply Fin.ext
  change j.val=0
  omega

abbrev BlockTree (p q : Fin (n+1)) :=
  ATree (grammar Prod.fst G.grammar) (decoratedEdge u) ⟨G.start,boundaryPair u G p q⟩

def blockYield {p q : Fin (n+1)} (t : BlockTree u G p q) : List (EdgeLetter A n) :=
  (t.eval (root G)).val.toList

theorem block_tree_indices (b : Fin (n+1)) (w : List A) (idx : List (Fin n)) :
    (∃ last, ∃ t : BlockTree u G b last,
      (blockYield u G t).map Prod.fst=w ∧ (blockYield u G t).filterMap Prod.snd=idx) ↔
      (FreeMonoid.ofList w∈G.lang ∧ SortedFrom b.val idx ∧ w=catBlocks u idx) := by
  constructor
  · rintro ⟨last,t,rfl,rfl⟩
    obtain ⟨old,hOld⟩ := erase_derivation Prod.fst t.forget
    refine ⟨⟨old,?_⟩,(decorated_paths_exact u b _ _).mp ⟨last,_,t.runs (root G),rfl,rfl⟩⟩
    change (old.eval (root G)).val = FreeMonoid.ofList ((blockYield u G t).map Prod.fst)
    apply FreeMonoid.toList.injective
    simpa only [blockYield,ATree.eval,FreeMonoid.toList_ofList] using (hOld (root G)).symm
  · rintro ⟨⟨old,hOld⟩,hSort,hWord⟩
    obtain ⟨last,z,hP,hMap,hIdx⟩ := (decorated_paths_exact u b w idx).mpr ⟨hSort,hWord⟩
    have hY : z.map Prod.fst=(old.eval (root G)).val.toList := by
      rw [hMap]
      exact (congrArg FreeMonoid.toList hOld).symm
    have hAll (j : Fin (G.grammar.fan G.start)) :
        z.map Prod.fst=(old.eval j).val.toList := by
      rw [root_only G j]
      exact hY
    obtain ⟨t,hT⟩ := lift_derivation Prod.fst (decoratedEdge u) old (boundaryPair u G b last)
      (fun _ => z) hAll (fun _ => hP)
    refine ⟨last,t,?_⟩
    rw [blockYield,hT (root G)]
    exact ⟨hMap,hIdx⟩

end P13.BooleanComparison
