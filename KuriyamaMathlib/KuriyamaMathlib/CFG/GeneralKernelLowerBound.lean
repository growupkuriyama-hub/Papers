import KuriyamaMathlib.CFG.AncestorHistory

/-! General kernel lower bound by induction on unused nonterminal labels.
The distinguished path follows the first symbol of T rather than requiring
a separate combinatorial tree-interval model. Prefix-only sibling blocks
are charged using rhs_prefix_block_bound. The label budget is justified by
minimum-cost derivations and genuine ancestor histories. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

theorem boundary_prefix_bound [Fintype N] [DecidableEq N]
    (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α)) (hK : SoundPrefixedPoint R I
      (fun A => closure (grammarLanguage R I) (K A)))
    (Rword T T₀ : Word α)
    (hc : CaptureCondition (grammarLanguage R I) Rword T T₀)
    (κ ρ : Nat) (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ)
    (hf : (grammarLanguage R I).Finite) (root : N) (hroot : root ∈ I) :
    ∀ (fuel : Nat) (A : N) (p q a b : Word α) (c k : Nat) (visited : Finset N),
      visited.card + fuel = Fintype.card N →
      CostContext R root A p q c →
      AncestorHistory R root A p q c visited →
      NodeCost R A (a ++ b) k →
      p ++ a = Rword → b ++ q = T → b ≠ [] →
      (∀ j, NodeCost R root (Rword ++ T) j → c + k ≤ j) →
      a.length ≤ ρ * fuel * max κ 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro A p q a b c k visited hcard outer hist bottom hp hq hb hmin
    have he : p ++ (a ++ b) ++ q = Rword ++ T := by
      calc
        _ = (p ++ a) ++ (b ++ q) := by simp only [List.append_assoc]
        _ = _ := by rw [hp, hq]
    have hnot := current_not_in_history R I root A hroot p q (a ++ b) c k
      visited hist bottom hf (fun j hj => hmin j (by simpa only [he] using hj))
    have hcount : (insert A visited).card ≤ Fintype.card N := by
      simpa using Finset.card_le_card (Finset.subset_univ (insert A visited))
    have hi : (insert A visited).card = visited.card + 1 := by simp [hnot]
    omega
  | succ fuel ih =>
    intro A p q a b c k visited hcard outer hist bottom hp hq hb hmin
    have he : p ++ (a ++ b) ++ q = Rword ++ T := by
      calc
        _ = (p ++ a) ++ (b ++ q) := by simp only [List.append_assoc]
        _ = _ := by rw [hp, hq]
    have hnot := current_not_in_history R I root A hroot p q (a ++ b) c k
      visited hist bottom hf (fun j hj => hmin j (by simpa only [he] using hj))
    rcases bottom with ⟨rhs, hr, dd⟩
    have hj : a.length < (a ++ b).length := by
      have hpos : 0 < b.length := List.length_pos_iff.mpr hb
      simp only [List.length_append]
      omega
    obtain ⟨pre, s, post, l, x, r, nL, nX, nR, hrhs, hw, hk,
      hle, hlt, dl, dx, dr⟩ := costDerives_locate R dd a.length hj
    obtain ⟨u, v, ha, hx, hba, hv⟩ := cut_append_middle hw hle hlt
    have hr' : R A (pre ++ s :: post) := hrhs ▸ hr
    have hprele : pre.length ≤ ρ := by
      have hn := hρ A _ hr'
      simp only [List.length_append, List.length_cons] at hn
      omega
    have hreach : ReachingContext R I A p q := by
      simpa using costContext_reach R I outer (ReachingContext.root root hroot)
    have hleft : l.length ≤ pre.length * max κ 1 := by
      apply rhs_prefix_block_bound R I K hK Rword T T₀ hc κ hκ A p q hreach
        pre [] (s :: post) [] l (x ++ r) u
      · simpa using hr'
      · rfl
      · exact costDerives_realizes R _ (leastClosed_closed R) dl
      · have h := costDerives_realizes R _ (leastClosed_closed R)
          (costDerives_append R dx dr)
        simpa using h
      · simpa only [List.append_nil, List.append_assoc, ← ha] using hp
      · calc
          (x ++ r) ++ q = u ++ (b ++ q) := by
            rw [hx, hba]
            simp only [List.append_assoc]
          _ = u ++ T := by rw [hq]
    have hleft' := hleft.trans (Nat.mul_le_mul_right (max κ 1) hprele)
    have hright : u.length ≤ ρ * fuel * max κ 1 := by
      cases s with
      | inr letter =>
        obtain ⟨heq, _⟩ := costDerives_one_terminal R letter x nX dx
        have hh : u.length + v.length = 1 := by
          have hl := congrArg List.length (hx.symm.trans heq)
          simpa using hl
        have hpos : 0 < v.length := List.length_pos_iff.mpr hv
        have hu : u.length = 0 := by omega
        simp [hu]
      | inl C =>
        obtain ⟨k', dChild, hnX⟩ := costDerives_one_nonterminal R C x nX dx
        have dChild' : NodeCost R C (u ++ v) k' := by simpa only [hx] using dChild
        have hi : (insert A visited).card = visited.card + 1 := by simp [hnot]
        apply ih C (p ++ l) (r ++ q) u v (c + nL + nR + 1) k' (insert A visited)
        · omega
        · exact CostContext.child outer hr' dl dr
        · exact ancestorHistory_child R root A C p q l r c nL nR pre post visited
            outer hist hr' dl dr
        · exact dChild'
        · simpa only [List.append_assoc, ← ha] using hp
        · rw [hba] at hq
          simpa only [List.append_assoc] using hq
        · exact hv
        · intro j hj
          have h := hmin j hj
          omega
    rw [ha, List.length_append, Nat.mul_succ, Nat.add_mul]
    omega

/-- Paper 09 thm:general-lower, nonempty suffix case.
Finiteness of the rule set and kernels is not required beyond the uniform
size bounds; the language and nonterminal alphabet must be finite. -/
theorem kernel_lower_bound_nonempty_suffix [Fintype N]
    (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α)) (hK : SoundPrefixedPoint R I
      (fun A => closure (grammarLanguage R I) (K A)))
    (Rword T T₀ : Word α)
    (hc : CaptureCondition (grammarLanguage R I) Rword T T₀)
    (hT : T ≠ []) (κ ρ : Nat)
    (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ)
    (hf : (grammarLanguage R I).Finite) :
    Rword.length ≤ ρ * Fintype.card N * max κ 1 := by
  classical
  obtain ⟨root, hroot, hw⟩ := ((hc Rword).mpr rfl).1
  obtain ⟨k, d, hmin⟩ := minimum_node_cost R root (Rword ++ T) hw
  apply boundary_prefix_bound R I K hK Rword T T₀ hc κ ρ hκ hρ hf root hroot
    (Fintype.card N) root [] [] Rword T 0 k ∅
  · simp
  · exact CostContext.root
  · exact ancestorHistory_empty R root
  · exact d
  · simp
  · simp
  · exact hT
  · intro j hj
    simpa only [Nat.zero_add] using (hmin j hj)

/-- Full general kernel lower bound, including epsilon prefix and suffix.
This is the statement of thm:general-lower in the shared mixed-rule semantics.
The two size parameters are arbitrary uniform bounds, so instantiating them
with maxima gives the manuscript's formula. -/
theorem general_kernel_lower_bound [Fintype N]
    (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α)) (hK : SoundPrefixedPoint R I
      (fun A => closure (grammarLanguage R I) (K A)))
    (Rword T T₀ : Word α)
    (hc : CaptureCondition (grammarLanguage R I) Rword T T₀)
    (κ ρ : Nat) (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ)
    (hf : (grammarLanguage R I).Finite) :
    Rword.length ≤ ρ * Fintype.card N * max κ 1 := by
  classical
  by_cases hT : T = []
  · subst T
    by_cases hR : Rword = []
    · simp [hR]
    have hw : Rword ∈ grammarLanguage R I := by
      simpa using ((hc Rword).mpr rfl).1
    obtain ⟨A, hA, hgen⟩ := hw
    have hcap := grammar_kernel_capture R I K hK Rword [] T₀ [] Rword [] A
      hc (by simp) (by simpa using ReachingContext.root (R := R) A hA) hgen
    have hlen := hκ A Rword hcap
    obtain ⟨k, ⟨rhs, hr, d⟩, _⟩ := minimum_node_cost R A Rword hgen
    have hrhs : rhs ≠ [] := by
      intro he
      subst rhs
      have hz := costDerives_realizes R _ (leastClosed_closed R) d
      exact hR hz
    have hρpos : 1 ≤ ρ := by
      have hp := List.length_pos_iff.mpr hrhs
      have hb := hρ A rhs hr
      omega
    have hNpos : 1 ≤ Fintype.card N := Fintype.card_pos_iff.mpr ⟨A⟩
    have hp : 1 ≤ ρ * Fintype.card N := by
      calc
        1 = 1 * 1 := rfl
        _ ≤ ρ * Fintype.card N := Nat.mul_le_mul hρpos hNpos
    calc
      Rword.length ≤ κ := hlen
      _ ≤ max κ 1 := Nat.le_max_left κ 1
      _ = 1 * max κ 1 := by simp
      _ ≤ ρ * Fintype.card N * max κ 1 := Nat.mul_le_mul_right _ hp
  · exact kernel_lower_bound_nonempty_suffix R I K hK Rword T T₀ hc hT κ ρ hκ hρ hf

end KuriyamaMathlib
