import P13.CappedCoreTreeReplay
import P13.NativeTargetSample

/-! The label space of a fixed-cap normalized grammar. Every private
label carries the identity of its owning counted rule. Distinct uses of
one ordered child position are therefore never conflated with a
position of a different rule. -/
namespace P13.MCFG.CappedPrivateLabels

open P13.MCFG.TupleLearning.NativeLearner (OldRule)
open CappedRowAlignment P13.Lower

variable {A N : Type} (G : CountedMCFG A N)

abbrev ChildPosition (q : OldRule G) := Fin q.val.2.rank
abbrev ChildStage (q : OldRule G) (i : ChildPosition G q) :=
  Fin (childEdits q.val.2.template i).length
abbrev HeadStage (q : OldRule G) := Fin (headEdits q.val.2.template).length

abbrev ChildLabel :=
  (q : OldRule G) × (i : ChildPosition G q) × ChildStage G q i

abbrev HeadLabel := (q : OldRule G) × HeadStage G q

abbrev Label := N ⊕ (ChildLabel G ⊕ HeadLabel G)

def fan : Label G → ℕ
  | .inl X => G.grammar.fan X
  | .inr (.inl ⟨q,i,_⟩) => G.grammar.fan (q.val.2.child i)
  | .inr (.inr ⟨q,_⟩) => G.grammar.fan q.val.1

theorem fan_pos (X : Label G) : 0 < fan G X := by
  rcases X with X | (⟨q,i,k⟩ | ⟨q,k⟩)
  · exact G.grammar.fan_pos X
  · exact G.grammar.fan_pos (q.val.2.child i)
  · exact G.grammar.fan_pos q.val.1

theorem fan_bound (f : ℕ) (h : ∀ X, G.grammar.fan X ≤ f) (X : Label G) : fan G X ≤ f := by
  rcases X with X | (⟨q,i,k⟩ | ⟨q,k⟩)
  · exact h X
  · exact h (q.val.2.child i)
  · exact h q.val.1

noncomputable def labelFintype [Fintype N] : Fintype (Label G) := by
  classical
  infer_instance

theorem label_card [Fintype N] :
    letI := labelFintype G
    Fintype.card (Label G) = Fintype.card N +
      ((∑ q : OldRule G, ∑ i : ChildPosition G q, (childEdits q.val.2.template i).length) +
        ∑ q : OldRule G, (headEdits q.val.2.template).length) := by
  classical
  unfold labelFintype
  rw [Fintype.card_sum,Fintype.card_sum]
  congr 2
  · rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro q _
    rw [Fintype.card_sigma]
    simp
  · rw [Fintype.card_sigma]
    simp

def old (X : N) : Label G := .inl X

def childAt (q : OldRule G) (i : ChildPosition G q) (k : ℕ)
    (hk : k ≤ (childEdits q.val.2.template i).length) : Label G :=
  if h : k = 0 then old G (q.val.2.child i)
  else .inr (.inl ⟨q,i,⟨k-1,by omega⟩⟩)

theorem childAt_fan (q : OldRule G) (i : ChildPosition G q) (k : ℕ)
    (hk : k ≤ (childEdits q.val.2.template i).length) :
    fan G (childAt G q i k hk) = G.grammar.fan (q.val.2.child i) := by
  unfold childAt
  split <;> rfl

def headAt (q : OldRule G) (k : ℕ)
    (hk : k ≤ (headEdits q.val.2.template).length) : Label G :=
  if h : k = (headEdits q.val.2.template).length then old G q.val.1
  else .inr (.inr ⟨q,⟨k,by omega⟩⟩)

theorem headAt_fan (q : OldRule G) (k : ℕ)
    (hk : k ≤ (headEdits q.val.2.template).length) :
    fan G (headAt G q k hk) = G.grammar.fan q.val.1 := by
  unfold headAt
  split <;> rfl

end P13.MCFG.CappedPrivateLabels
