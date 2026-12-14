import P13.MeteredNativeMembership
import P13.OneSidedComputedThickness
import P13.MeteredBoundedInventory

/-! The bounded-product cover suffices for positive inclusion testing:
every extra candidate is tested by both grammars. This lets the
implementation omit the regular filter without changing the answer. -/
namespace P13.Comparison.Metered

open P11.FixedTyping P11.WordWork P13.Lower P13.TupleContext P13.Collect
open P13.MCFG P13.MCFG.FanOne P13.MCFG.QueryChart
open P13.MCFG.TupleLearning.NativeLearner
open P13.Collect.BoundedWordEnumeration.Metered

variable {A N M : Type} [DecidableEq A] [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]

local instance inclusionWordEq : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def acceptsAll (G : CountedMCFG A N) (H : CountedMCFG A M)
    (left : List (RuleId G.grammar)) (right : List (RuleId H.grammar)) (f₁ f₂ : ℕ)
    (e e' : Bool) (Test : List (Word A)) : Work Bool :=
  all (fun w =>
    let a := queryWithEmpty G w left f₁ e
    let b := queryWithEmpty H w right f₂ e'
    ⟨!a.value || b.value,a.steps+b.steps+2⟩) Test

theorem acceptsAll_exact (G : CountedMCFG A N) (H : CountedMCFG A M)
    (left : List (RuleId G.grammar)) (right : List (RuleId H.grammar))
    (hL : ∀ r,r∈left ↔ r∈G.ruleTable) (hR : ∀ r,r∈right ↔ r∈H.ruleTable)
    (f₁ f₂ : ℕ) (hf₁ : ∀ X,G.grammar.fan X≤f₁) (hf₂ : ∀ X,H.grammar.fan X≤f₂)
    (e e' : Bool) (Test : List (Word A)) :
    (acceptsAll G H left right f₁ f₂ e e' Test).value=true ↔
      ∀ w∈Test,w∈withEmpty G.lang e → w∈withEmpty H.lang e' := by
  unfold acceptsAll
  rw [all_spec]
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hw
  let a := queryWithEmpty G w left f₁ e
  let b := queryWithEmpty H w right f₂ e'
  have ha : a.value=true ↔ w∈withEmpty G.lang e :=
    queryWithEmpty_correct G w left hL f₁ hf₁ e
  have hb : b.value=true ↔ w∈withEmpty H.lang e' :=
    queryWithEmpty_correct H w right hR f₂ hf₂ e'
  change (!a.value || b.value)=true ↔ _
  rw [←ha,←hb]
  cases a.value <;> cases b.value <;> decide

def queryBudget (g n f R : ℕ) := materializeBudget g n f R+(runBudget g n f R+setupBudget g n f)+2

theorem queryBudget_mono_len (g f R : ℕ) {n l : ℕ} (h : n≤l) :
    queryBudget g n f R≤queryBudget g l f R := by
  unfold queryBudget materializeBudget runBudget setupBudget chartFuel buildRuleBudget
    pieceInventoryBudget testCost rosterChoices pieceBudget enumerateCost
    P13.MeteredDependent.debit entryBudget P13.MeteredDedup.debit cacheBudget
  gcongr

theorem acceptsAll_steps (G : CountedMCFG A N) (H : CountedMCFG A M)
    (left : List (RuleId G.grammar)) (right : List (RuleId H.grammar))
    (hl : left.Nodup) (hr : right.Nodup)
    (hL : ∀ r,r∈left ↔ r∈G.ruleTable) (hR : ∀ r,r∈right ↔ r∈H.ruleTable)
    (f₁ f₂ R₁ R₂ : ℕ) (hf₁ : ∀ X,G.grammar.fan X≤f₁) (hf₂ : ∀ X,H.grammar.fan X≤f₂)
    (hR₁ : G.RuleRankLE R₁) (hR₂ : H.RuleRankLE R₂)
    (e e' : Bool) (Test : List (Word A)) (n : ℕ) (hN : ∀ w∈Test,w.length≤n) :
    (acceptsAll G H left right f₁ f₂ e e' Test).steps ≤
      1+Test.length*(queryBudget G.g n f₁ R₁+queryBudget H.g n f₂ R₂+3) := by
  have h (w : Word A) (hw : w∈Test) :
      (queryWithEmpty G w left f₁ e).steps+(queryWithEmpty H w right f₂ e').steps+2≤
        queryBudget G.g n f₁ R₁+queryBudget H.g n f₂ R₂+2 :=
    Nat.add_le_add_right (Nat.add_le_add
      ((queryWithEmpty_meter G w left hl hL f₁ R₁ hf₁ hR₁ e).trans (queryBudget_mono_len _ _ _ (hN w hw)))
      ((queryWithEmpty_meter H w right hr hR f₂ R₂ hf₂ hR₂ e').trans (queryBudget_mono_len _ _ _ (hN w hw)))) 2
  unfold acceptsAll
  have ht := all_steps (fun w : Word A =>
    (⟨!(queryWithEmpty G w left f₁ e).value || (queryWithEmpty H w right f₂ e').value,
      (queryWithEmpty G w left f₁ e).steps+(queryWithEmpty H w right f₂ e').steps+2⟩ : Work Bool))
    Test _ h
  convert ht using 1

def boundedCheck (G : CountedMCFG A N) (H : CountedMCFG A M)
    (left : List (RuleId G.grammar)) (right : List (RuleId H.grammar)) (f₁ f₂ : ℕ)
    (e e' : Bool) (bs : List (Word A)) (n : ℕ) : Work Bool :=
  (boundedList bs n (fun _ => .ret true)).thenDo (acceptsAll G H left right f₁ f₂ e e')

theorem boundedCheck_exact (G : CountedMCFG A N) (H : CountedMCFG A M)
    (left : List (RuleId G.grammar)) (right : List (RuleId H.grammar))
    (hL : ∀ r,r∈left ↔ r∈G.ruleTable) (hR : ∀ r,r∈right ↔ r∈H.ruleTable)
    (f₁ f₂ : ℕ) (hf₁ : ∀ X,G.grammar.fan X≤f₁) (hf₂ : ∀ X,H.grammar.fan X≤f₂)
    (e e' : Bool) (bs : List (Word A)) (n : ℕ) :
    (boundedCheck G H left right f₁ f₂ e e' bs n).value=true ↔
      ∀ w,Fits bs w → w.length≤n → w∈withEmpty G.lang e → w∈withEmpty H.lang e' := by
  unfold boundedCheck Work.thenDo
  rw [acceptsAll_exact G H left right hL hR f₁ f₂ hf₁ hf₂]
  simp only [boundedList_mem,BoundedWordEnumeration.words_exact,Work.ret,and_true]
  exact ⟨fun h w hf hl => h w ⟨hf,hl⟩,fun h w hw => h w hw.1 hw.2⟩

def inclusionBudget (m C g h n f₁ f₂ R₁ R₂ : ℕ) :=
  invBudget m C n 1+2+(n+1)^m*(queryBudget g n f₁ R₁+queryBudget h n f₂ R₂+3)

theorem boundedCheck_steps (G : CountedMCFG A N) (H : CountedMCFG A M)
    (left : List (RuleId G.grammar)) (right : List (RuleId H.grammar))
    (hl : left.Nodup) (hr : right.Nodup)
    (hL : ∀ r,r∈left ↔ r∈G.ruleTable) (hR : ∀ r,r∈right ↔ r∈H.ruleTable)
    (f₁ f₂ R₁ R₂ : ℕ) (hf₁ : ∀ X,G.grammar.fan X≤f₁) (hf₂ : ∀ X,H.grammar.fan X≤f₂)
    (hR₁ : G.RuleRankLE R₁) (hR₂ : H.RuleRankLE R₂)
    (e e' : Bool) (bs : List (Word A)) (n : ℕ) :
    (boundedCheck G H left right f₁ f₂ e e' bs n).steps≤
      inclusionBudget bs.length (blockMass bs) G.g H.g n f₁ f₂ R₁ R₂ := by
  let U := boundedList bs n (fun _ => .ret true)
  have hN (w : Word A) (hw : w∈U.value) : w.length≤n :=
    ((BoundedWordEnumeration.words_exact bs n _ w).mp ((boundedList_mem bs n _ w).mp hw)).2.1
  obtain ⟨hs,hl'⟩ := boundedList_bounds bs n (fun _ => .ret true) 1 (fun _ _ => le_rfl)
  have ht := acceptsAll_steps G H left right hl hr hL hR f₁ f₂ R₁ R₂ hf₁ hf₂ hR₁ hR₂ e e' U.value n hN
  change U.value.length≤(n+1)^bs.length at hl'
  have hh := Nat.mul_le_mul_right (queryBudget G.g n f₁ R₁+queryBudget H.g n f₂ R₂+3) hl'
  change U.steps≤_ at hs
  change U.steps+(acceptsAll G H left right f₁ f₂ e e' U.value).steps+1≤_
  unfold inclusionBudget
  omega

end P13.Comparison.Metered
