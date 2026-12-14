import P13.ParikhCFGBridge
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex

/-! Recover an actual finite list roster for normalized CFG
labels. A canonical list order is obtained from the supplied
explicit terminal and nonterminal lists, not from classical choice. -/
namespace P13.Parikh
open P11.FixedTyping

variable {N A : Type*} [DecidableEq N] [DecidableEq A] (ls : Roster N A)

def symbolKey : A⊕N→ℕ
  | .inl a => 2*ls.alphabet.idxOf a
  | .inr n => 2*ls.nts.idxOf n+1

theorem symbolKey_inj : Function.Injective (symbolKey ls) := by
  intro a b he
  cases a <;> cases b <;> simp only [symbolKey] at he
  · exact congrArg Sum.inl ((List.idxOf_inj (ls.alphabet_all _) (ls.alphabet_all _)).mp (by omega))
  · omega
  · omega
  · exact congrArg Sum.inr ((List.idxOf_inj (ls.nts_all _) (ls.nts_all _)).mp (by omega))

def ruleKey (r : N×List (A⊕N)) : List ℕ :=
  ls.nts.idxOf r.1 :: r.2.map (symbolKey ls)

theorem ruleKey_injective : Function.Injective (ruleKey ls) := by
  rintro ⟨X,u⟩ ⟨Y,v⟩ h
  obtain ⟨h1,h2⟩ := List.cons.inj h
  exact Prod.ext ((List.idxOf_inj (ls.nts_all _) (ls.nts_all _)).mp h1)
    (List.map_injective_iff.mpr (symbolKey_inj ls) h2)

variable (G : GeneralCFG N A)

def ruleList : List (N×List (A⊕N)) :=
  letI : LinearOrder (N×List (A⊕N)) := LinearOrder.lift' (ruleKey ls) (ruleKey_injective ls)
  G.rules.sort (· ≤ ·)

theorem ruleList_exact (r : N×List (A⊕N)) : r∈ruleList ls G ↔ r∈G.rules := by
  unfold ruleList
  exact Finset.mem_sort ..

def ruleNames : List G.RuleName :=
  (ruleList ls G).attach.map (fun r => ⟨r.val,(ruleList_exact ls G r.val).mp r.property⟩)

theorem ruleNames_full (r : G.RuleName) : r∈ruleNames ls G :=
  List.mem_map.mpr ⟨⟨r.val,(ruleList_exact ls G r.val).mpr r.property⟩,by simp,Subtype.ext rfl⟩

def tailLabels : List G.Suffix :=
  (ruleNames ls G).flatMap fun r =>
    r.val.2.tails.attach.map (fun v => ⟨r,⟨v.val,(List.mem_tails _ _).mp v.property⟩⟩)

theorem tailLabels_full (t : G.Suffix) : t∈tailLabels ls G := by
  obtain ⟨r,tail,ht⟩ := t
  apply List.mem_flatMap.mpr
  refine ⟨r,ruleNames_full ls G r,List.mem_map.mpr ?_⟩
  exact ⟨⟨tail,(List.mem_tails _ _).mpr ht⟩,by simp,rfl⟩

def binaryRoster : Roster G.Label A :=
  ⟨ls.nts.map Sum.inl ++ ls.alphabet.map (fun a => Sum.inr (Sum.inl a)) ++
    (tailLabels ls G).map (fun s => Sum.inr (Sum.inr s)),ls.alphabet,by
      rintro (X|(a|s))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨X,ls.nts_all X,rfl⟩))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨a,ls.alphabet_all a,rfl⟩))
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨s,tailLabels_full ls G s,rfl⟩),
    ls.alphabet_all⟩

end P13.Parikh
