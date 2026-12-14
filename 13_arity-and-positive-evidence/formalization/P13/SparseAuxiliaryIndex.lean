import P13.SparseExpandedRule
import P13.SparseBlockGrammar
import P13.NativeTargetSample

/-! The literal grammar uses only finitely many program labels:
each is owned by one old counted rule and one particular block
occurrence of that rule. No other source rules can reference it. -/
namespace P13.MCFG.LiteralBlocks.BlockProgram

variable {A : Type*}

theorem Contains.trans {p q t : BlockProgram A} (h : Contains p q) (h' : Contains q t) : Contains p t := by
  induction h' with
  | self => exact h
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem contains_concat {p l r : BlockProgram A} :
    Contains p (.concat l r) ↔ p=.concat l r ∨ Contains p l ∨ Contains p r := by
  constructor
  · intro h
    cases h with
    | self => exact .inl rfl
    | left h => exact .inr (.inl h)
    | right h => exact .inr (.inr h)
  · rintro (rfl|h|h)
    · exact .self _
    · exact .left h
    · exact .right h

theorem contains_literal {p : BlockProgram A} {a : A} :
    Contains p (.literal a) ↔ p=.literal a := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .self _

noncomputable def subprograms : BlockProgram A→Finset (BlockProgram A)
  | .literal a => {.literal a}
  | .concat l r => by
      classical
      exact insert (.concat l r) (subprograms l∪subprograms r)

theorem subprograms_exact {p q : BlockProgram A} : p∈q.subprograms ↔ Contains p q := by
  classical
  induction q with
  | literal a => simpa only [subprograms,Finset.mem_singleton] using (contains_literal (p:=p) (a:=a)).symm
  | concat l r hl hr => simp only [subprograms,Finset.mem_insert,Finset.mem_union,hl,hr,contains_concat]

theorem subprograms_count (p : BlockProgram A) : p.subprograms.card≤p.nodes := by
  classical
  induction p with
  | literal a => simp [subprograms,nodes]
  | concat l r hl hr =>
    rw [subprograms,nodes]
    have h : (subprograms l∪subprograms r).card≤(subprograms l).card+(subprograms r).card :=
      Finset.card_union_le _ _
    have h' := Finset.card_insert_le (.concat l r) (subprograms l∪subprograms r)
    omega

end P13.MCFG.LiteralBlocks.BlockProgram

namespace P13.MCFG.SparseConversion
open P11.FixedTyping P13.Lower P13.MCFG.LiteralBlocks
open P13.MCFG.TupleLearning.NativeLearner

variable {A : Type*} {N : Type} (G : CountedMCFG A N)

abbrev BlockId (q : OldRule G) := Fin (lettersList q.val.2.template).length

noncomputable def blockWord (q : OldRule G) (j : BlockId G q) : PosWord A :=
  (lettersList q.val.2.template)[j.val]

noncomputable def program (q : OldRule G) (j : BlockId G q) : BlockProgram A :=
  BlockProgram.make (blockWord G q j)

abbrev BlockLabel (q : OldRule G) (j : BlockId G q) :=
  {b : BlockProgram A // b∈(program G q j).subprograms}

abbrev Aux :=
  (q : OldRule G) × (j : BlockId G q) × BlockLabel G q j

abbrev Label := N ⊕ Aux G

noncomputable instance : Fintype (Aux G) := by
  classical
  unfold Aux
  infer_instance

noncomputable def size (q : OldRule G) (j : BlockId G q) : ℕ :=
  (program G q j).nodes

theorem aux_card :
    Fintype.card (Aux G)≤∑ q : OldRule G, ∑ j : BlockId G q, size G q j := by
  classical
  rw [Fintype.card_sigma]
  apply Finset.sum_le_sum
  intro q _
  rw [Fintype.card_sigma]
  apply Finset.sum_le_sum
  intro j _
  rw [Fintype.card_coe]
  exact BlockProgram.subprograms_count _

noncomputable def freshChild (q : OldRule G) (j : BlockId G q) : Aux G :=
  ⟨q,j,⟨program G q j,BlockProgram.subprograms_exact.mpr (.self _)⟩⟩

def fan : Label G → ℕ
  | .inl X => G.grammar.fan X
  | .inr _ => 1

theorem fan_pos (X : Label G) : 0<fan G X := by
  cases X with
  | inl X => exact G.grammar.fan_pos X
  | inr x => exact Nat.one_pos

theorem fan_le {f : ℕ} (h : ∀ X, G.grammar.fan X≤f) (hf : 0<f) (X : Label G) :
    fan G X≤f := by
  cases X with
  | inl X => exact h X
  | inr x => exact hf

end P13.MCFG.SparseConversion
