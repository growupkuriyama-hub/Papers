import P11.CFGScaleBudget
import P11.SentinelParitySelection

/-! The arithmetic conclusion of a valid interchange.
The hypothesis that the spliced literal word has the indicated
canonical value is separate from the record/counting argument. -/

namespace P11.FixedTyping.BinaryCFG

open FreeMonoid

variable {A : Type*}

namespace CanonicalWindow

theorem inside_masks_agree {L : Set (FreeMonoid A)} {a ω : FreeMonoid A}
    {n b P d exterior : ℕ} (w : CanonicalWindow L a ω n b P d exterior)
    {weights : List ℕ} (hs : CodeWeights.Superincreasing weights)
    {bs cs : List Bool} (hb : bs.length=weights.length) (hc : cs.length=weights.length)
    {cap : ℕ} (hcap : cap≤w.value)
    (hf : CodeWeights.selectedSum weights bs≤cap) (hg : CodeWeights.selectedSum weights cs≤cap)
    (hdiv₁ : d ∣ CodeWeights.selectedSum weights bs) (hdiv₂ : d ∣ CodeWeights.selectedSum weights cs)
    (hsmall : ∀ p>0, WordDist L a (a^(1+p)) →
      (∀ u, w.leastDistance≤u → d ∣ u →
        (w.leftWord*(a^(u-w.leastDistance)*(ω*a^(w.leastDistance-b)))*w.rightWord ∈ L ↔
          Nat.lcm d p ∣ max w.value u - min w.value u)) → cap<Nat.lcm d p)
    (hscope : w.leastDistance≤w.value-CodeWeights.selectedSum weights bs+CodeWeights.selectedSum weights cs)
    (haccept : w.leftWord*
        (a^(w.value-CodeWeights.selectedSum weights bs+CodeWeights.selectedSum weights cs-w.leastDistance)*
          (ω*a^(w.leastDistance-b)))*w.rightWord ∈ L) :
    bs=cs := by
  let u := CodeWeights.selectedSum weights bs
  let v := CodeWeights.selectedSum weights cs
  let V' := w.value-u+v
  have hV : d ∣ V' := Nat.dvd_add (Nat.dvd_sub w.value_multiple hdiv₁) hdiv₂
  have hu : u≤w.value := hf.trans hcap
  apply CodeWeights.selectedSum_injective hs hb hc
  rcases w.acceptance_test with hsingle | ⟨p,hp,hperiod,htest⟩
  · have he : V'=w.value := (hsingle V' hscope hV).mp haccept
    change u=v
    dsimp only [V'] at he
    omega
  · have hh := (htest V' hscope hV).mp haccept
    have he : max w.value V' - min w.value V' = max u v - min u v := by
      dsimp only [V']
      omega
    rw [he] at hh
    exact CodeWeights.equal_of_small_congruent (hsmall p hp hperiod htest) hf hg hh

end CanonicalWindow
end P11.FixedTyping.BinaryCFG
