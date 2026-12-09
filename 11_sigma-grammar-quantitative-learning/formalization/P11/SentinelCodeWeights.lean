import P11.SentinelCodeProduct

/-! Index-level uniqueness for the interchange step. Distinct
selected code indices are certified by their weights, not by
injectivity of a parser for their literal concatenations. -/

namespace P11.FixedTyping.CodeWeights

/-- Descending order: each weight exceeds the sum of all those
after it. -/
def Superincreasing : List ℕ → Prop
  | [] => True
  | x::xs => xs.sum<x ∧ Superincreasing xs

def ratioChain : List ℕ → Prop
  | [_] => True
  | x::y::xs => 2*y≤x ∧ ratioChain (y::xs)
  | [] => True

/-- The factor four in the selected scales is more than enough:
any descending positive factor-two chain is superincreasing. -/
theorem superincreasing_of_ratio : ∀ xs, (∀ x ∈ xs, 0<x) →
    ratioChain xs → Superincreasing xs
  | [], _, _ => trivial
  | [x], hp, _ => by
    exact ⟨hp x (by simp),trivial⟩
  | x::y::xs, hp, h => by
    obtain ⟨hy,ht⟩ := h
    have htail := superincreasing_of_ratio (y::xs)
      (fun z hz => hp z (List.mem_cons_of_mem _ hz)) ht
    refine ⟨?_,htail⟩
    change y+xs.sum < x
    have hs : xs.sum<y := htail.1
    omega

def selectedSum : List ℕ → List Bool → ℕ
  | x::xs, b::bs => (if b then x else 0) + selectedSum xs bs
  | _, _ => 0

theorem selectedSum_le (xs : List ℕ) (bs : List Bool) : selectedSum xs bs ≤ xs.sum := by
  induction xs generalizing bs with
  | nil => simp [selectedSum]
  | cons x xs ih =>
    cases bs with
    | nil => simp [selectedSum]
    | cons b bs =>
      have h := ih bs
      cases b <;> simp [selectedSum] <;> omega

/-- For masks on the same fixed ordered index set, equality of
total weight determines equality of the entire selected subset. -/
theorem selectedSum_injective {xs : List ℕ} (hs : Superincreasing xs)
    {bs cs : List Bool} (hb : bs.length=xs.length) (hc : cs.length=xs.length)
    (he : selectedSum xs bs=selectedSum xs cs) : bs=cs := by
  induction xs generalizing bs cs with
  | nil => rw [List.length_nil] at hb hc; simp [List.length_eq_zero_iff.mp hb,List.length_eq_zero_iff.mp hc]
  | cons x xs ih =>
    obtain ⟨h₀,ht⟩ := hs
    cases bs with
    | nil => simp at hb
    | cons b bs =>
      cases cs with
      | nil => simp at hc
      | cons c cs =>
        have hbl : bs.length=xs.length := by simpa using hb
        have hcl : cs.length=xs.length := by simpa using hc
        have hbs := selectedSum_le xs bs
        have hcs := selectedSum_le xs cs
        cases b <;> cases c <;> simp [selectedSum] at he
        · rw [ih ht hbl hcl he]
        · omega
        · omega
        · have hst : selectedSum xs bs=selectedSum xs cs := by omega
          rw [ih ht hbl hcl hst]

/-- The two sums in an interchange record agree if they agree
modulo a period strictly larger than either sum. -/
theorem equal_of_small_congruent {r u v W : ℕ}
    (hW : W<r) (hu : u≤W) (hv : v≤W) (h : r ∣ max u v - min u v) : u=v := by
  by_contra hn
  have hp : 0 < max u v - min u v := by omega
  have hd := Nat.le_of_dvd hp h
  omega

end P11.FixedTyping.CodeWeights
