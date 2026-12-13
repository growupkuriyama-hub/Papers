import P13.ShortExteriorEvidence

/-! Count the actual learner's sample and semantic lock using the
short exteriors; including a cheapest repeated datum costs only one
extra example. The cost is word length plus one, including epsilon. -/
namespace P13.ShortExterior
open P11 P11.FixedTyping P11.FixedTyping.NullableBinaryCFG P11.FixedTyping.DirectWordRec FreeMonoid

variable {N A M : Type*} [Monoid M] [Fintype N] [Fintype A] [DecidableEq A] [DecidableEq M]
    {G : NullableBinaryCFG N A} {s : Word A →* M}

local instance : DecidableEq (Word A) := wordListDecEq

theorem executable_cost {U T : ℕ} (R : Representatives G s U) (E : Exteriors G T)
    (hP : ∀ X, Nonempty (G.Parse X)) (hs : WordSubst G.lang s) (hL : G.lang.Nonempty) :
    let bound := (2*Fintype.card N+Fintype.card G.Production+1)*(T+2*max 1 U+1)
    ∃ F σ, Characteristic s G.lang F ∧
      TxtExOn (executableMachine s).hyp (executableMachine s).lang G.lang ∧
      SemanticLock (executableMachine s).hyp (executableMachine s).lang G.lang σ ∧
      (∑ w ∈ F, (w.length+1))≤bound ∧ (σ.map fun w => w.length+1).sum≤bound := by
  let B := 2*Fintype.card N+Fintype.card G.Production
  let W := T+2*max 1 U+1
  let F := evidence R E
  have hC := characteristic R E hP hs
  obtain ⟨a,ha,_,σ,hσ,he⟩ := executableMachine_cheapest_lock hL hC
  have hCost : (∑ w ∈ F, (w.length+1))≤B*W := by
    calc
      _ ≤ ∑ _w ∈ F, W := Finset.sum_le_sum (evidence_word_length R E)
      _ = F.card*W := by simp
      _ ≤ _ := Nat.mul_le_mul_right W (evidence_card R E)
  refine ⟨F,σ,hC,executableMachine_txtEx hs hC,hσ,hCost.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),?_⟩
  change (σ.map fun w => w.length+1).sum≤(B+1)*W
  rw [he,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add hCost (evidence_word_length R E _ ha)

end P13.ShortExterior
