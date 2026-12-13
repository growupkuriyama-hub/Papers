import P13.MCFGSubstring
import P13.CountedMCFGSize
import P13.FiniteRuleChart
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Sigma.Basic

/-! Explicit finite substring entries for a query word. An entry
stores the tuple values, not endpoints: equal substrings are merged
before marking the table. -/
namespace P13.MCFG.QueryChart

open P11.FixedTyping P13.Lower P13.MCFG.FanOne P13.MCFG.Substring
open P13.FiniteRuleChart

variable {A N : Type*} [DecidableEq A] [DecidableEq N]

local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

abbrev Piece (w : Word A) := {u : (↑(Substring.words w) : Set (Word A)) // u.val≠1}

theorem piece_card (w : Word A) :
    Fintype.card (Piece w)≤(w.length+1)^2 :=
  (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
    ((Fintype.card_coe (Substring.words w)).le.trans (Substring.words_card w))

variable (G : CountedMCFG A N) (w : Word A)

abbrev Saved (d : ℕ) := Fin d→Piece w

abbrev Entry := (X : N) × Saved w (G.grammar.fan X)

def value {d : ℕ} (a : Saved w d) : Tuple A d := fun i => ⟨(a i).val.val,(a i).property⟩

def store {d : ℕ} (a : Tuple A d) (ha : ∀ i, (a i).val∈Substring.words w) : Saved w d :=
  fun i => ⟨⟨(a i).val,ha i⟩,(a i).property⟩

theorem store_value {d : ℕ} (a : Tuple A d) (ha : ∀ i, (a i).val∈Substring.words w) :
    value w (store w a ha)=a := by
  funext i
  exact Subtype.ext rfl

theorem value_store {d : ℕ} (a : Saved w d) :
    store w (value w a) (fun i => (a i).val.property)=a := by
  funext i
  exact Subtype.ext (Subtype.ext rfl)

theorem value_injective {d : ℕ} : Function.Injective (value w (d:=d)) := by
  intro x y h
  funext i
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : PosWord A => z.val) (congrFun h i)

instance entryDecidableEq : DecidableEq (Entry G w) :=
  inferInstanceAs (DecidableEq (Sigma (fun X : N => Fin (G.grammar.fan X)→Piece w)))

def chartSpace [Fintype N] : Finset (Entry G w) := Finset.univ

omit [DecidableEq N] in
theorem entry_count [Fintype N] (f : ℕ) (hf : ∀ X, G.grammar.fan X≤f) :
    (chartSpace G w).card≤Fintype.card N*(w.length+1)^(2*f) := by
  unfold chartSpace
  rw [Finset.card_univ,Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : N, (w.length+1)^(2*f) := by
      apply Finset.sum_le_sum
      intro X _
      rw [Fintype.card_fun,Fintype.card_fin, pow_mul]
      exact (Nat.pow_le_pow_left (piece_card w) _).trans
        (Nat.pow_le_pow_right (pow_pos (Nat.succ_pos _) _) (hf X))
    _ = _ := by simp [Nat.mul_comm]

abbrev Choice (r : RuleId G.grammar) :=
  (i : Fin r.2.rank) → Saved w (G.grammar.fan (r.2.child i))

def produced (r : RuleId G.grammar) (xs : Choice G w r) : Tuple A (G.grammar.fan r.1) :=
  r.2.template.eval (fun i => value w (xs i))

def CanStore (r : RuleId G.grammar) (xs : Choice G w r) : Prop :=
  ∀ i, (produced G w r xs i).val∈Substring.words w

instance (r : RuleId G.grammar) (xs : Choice G w r) : Decidable (CanStore G w r xs) := by
  unfold CanStore
  infer_instance

def instanceRule (r : RuleId G.grammar) (xs : Choice G w r)
    (h : CanStore G w r xs) : FiniteRuleChart.Rule (Entry G w) where
  head := ⟨r.1,store w (produced G w r xs) h⟩
  inputs := List.ofFn (fun i => (⟨r.2.child i,xs i⟩ : Entry G w))

def oneTable (r : RuleId G.grammar) : Finset (FiniteRuleChart.Rule (Entry G w)) :=
  ((Finset.univ : Finset (Choice G w r)).filter (CanStore G w r)).attach.image
    (fun xs => instanceRule G w r xs.val (Finset.mem_filter.mp xs.property).2)

def table : Finset (FiniteRuleChart.Rule (Entry G w)) :=
  G.ruleTable.biUnion (oneTable G w)

theorem table_exact {p : FiniteRuleChart.Rule (Entry G w)} :
    p∈table G w ↔
      ∃ r : RuleId G.grammar, r∈G.ruleTable ∧
        ∃ xs : Choice G w r, ∃ h : CanStore G w r xs, p=instanceRule G w r xs h := by
  rw [table,Finset.mem_biUnion]
  constructor
  · rintro ⟨r,hr,hP⟩
    obtain ⟨xs,_,he⟩ := Finset.mem_image.mp hP
    exact ⟨r,hr,xs.val,(Finset.mem_filter.mp xs.property).2,he.symm⟩
  · rintro ⟨r,hr,xs,hP,rfl⟩
    let v : {q : Choice G w r //
        q ∈ (Finset.univ : Finset (Choice G w r)).filter (CanStore G w r)} :=
      ⟨xs,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP⟩⟩
    exact ⟨r,hr,Finset.mem_image.mpr ⟨v,Finset.mem_attach _ _,rfl⟩⟩

end P13.MCFG.QueryChart
