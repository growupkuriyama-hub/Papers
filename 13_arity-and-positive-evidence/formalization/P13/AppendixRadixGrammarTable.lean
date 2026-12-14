import P13.AppendixRadixAligned
import P13.AppendixLinearGrammarTable
import Mathlib.Tactic.Ring

/-! Implement one radix expansion by n+1 binary doublings.
Stage zero is an explicit unit rule to the preceding level. -/
namespace P13.AppendixRadix
open P11.FixedTyping
open scoped BigOperators

abbrev Letter (D : ℕ) := Fin (D+1)
abbrev NT (D n : ℕ) := Fin (D+2) ⊕ (Fin (D+1)×Fin (n+1))
abbrev Tag (D n : ℕ) := Fin (D+1) ⊕ Fin (D+1) ⊕ (Fin (D+1)×Fin n) ⊕ Fin (D+1)
def last (n : ℕ) : Fin (n+1) := ⟨n,Nat.lt_succ_self _⟩

def rule {D n : ℕ} : Tag D n→NT D n×List (Letter D⊕NT D n)
  | .inl h => (.inl h.castSucc,[.inl h])
  | .inr (.inl h) => (.inr (h,0),[.inr (.inl h.castSucc)])
  | .inr (.inr (.inl (h,j))) =>
    (.inr (h,j.succ),[.inr (.inr (h,j.castSucc)),.inr (.inr (h,j.castSucc))])
  | .inr (.inr (.inr h)) =>
    (.inl h.succ,[.inr (.inr (h,last n)),.inr (.inr (h,last n))])

def grammar (D n : ℕ) : GeneralCFG (NT D n) (Letter D) :=
  ⟨{.inl (last (D+1))},(Finset.univ : Finset (Tag D n)).image rule⟩

def radix (n : ℕ) : ℕ := 2^(n+1)

theorem legal {D n : ℕ} (t : Tag D n) : rule t∈(grammar D n).rules :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem rule_cases {D n : ℕ} {r : NT D n×List (Letter D⊕NT D n)}
    (h : r∈(grammar D n).rules) : ∃ t : Tag D n,rule t=r := by
  obtain ⟨t,_,he⟩ := Finset.mem_image.mp h
  exact ⟨t,he⟩

theorem rule_inj (D n : ℕ) : Function.Injective (rule (D:=D) (n:=n)) := by
  intro a b h
  rcases a with (a|(a|(⟨a,j⟩|a))) <;>
    rcases b with (b|(b|(⟨b,l⟩|b))) <;> simp [rule] at h ⊢
  all_goals exact h

def size (D n : ℕ) : ℕ :=
  Fintype.card (NT D n)+∑ r∈(grammar D n).rules,(1+P13.AppendixLinear.arity r.2+r.2.length)

theorem grammar_size (D n : ℕ) : size D n ≤ 13*(D+1)*(n+1) := by
  unfold size grammar
  rw [Finset.sum_image (rule_inj D n).injOn]
  simp [NT,Tag,Fintype.sum_sum_type,rule,P13.AppendixLinear.arity,Finset.sum_const,
    Nat.add_mul,Nat.mul_add]
  ring_nf
  omega

theorem rules_binary_positive {D n : ℕ} {r : NT D n×List (Letter D⊕NT D n)}
    (h : r∈(grammar D n).rules) : P13.AppendixLinear.arity r.2≤2 ∧ r.2≠[] := by
  obtain ⟨t,rfl⟩ := rule_cases h
  rcases t with (t|(t|(⟨t,j⟩|t))) <;> simp [rule,P13.AppendixLinear.arity]

end P13.AppendixRadix
