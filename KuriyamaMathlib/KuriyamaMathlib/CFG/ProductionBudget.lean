import KuriyamaMathlib.CFG.GeneralKernelLowerBound
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Sum-of-distinct-production-length budget for the boundary spine.
Unlike the uniform rho bound, each visited production is charged only once.
The production set may include extra rules; only coverage is required. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
open scoped BigOperators
universe u v
variable {α : Type u} {N : Type v}

theorem boundary_production_budget [Fintype N] [DecidableEq N] [DecidableEq α]
    (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α)) (hK : SoundPrefixedPoint R I
      (fun A => closure (grammarLanguage R I) (K A)))
    (Rword T T₀ : Word α)
    (hc : CaptureCondition (grammarLanguage R I) Rword T T₀)
    (κ : Nat) (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    
    (hf : (grammarLanguage R I).Finite) (root : N) (hroot : root ∈ I) :
    ∀ (fuel : Nat) (A : N) (p q a b : Word α) (c k : Nat) (visited : Finset N)
      (available : Finset (N × List (MixedSymbol N α))),
      (∀ B rhs, R B rhs → B ∉ visited → (B,rhs) ∈ available) →
      visited.card + fuel = Fintype.card N →
      CostContext R root A p q c →
      AncestorHistory R root A p q c visited →
      NodeCost R A (a ++ b) k →
      p ++ a = Rword → b ++ q = T → b ≠ [] →
      (∀ j, NodeCost R root (Rword ++ T) j → c + k ≤ j) →
      a.length ≤ (∑ p ∈ available, p.2.length) * max κ 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro A p q a b c k visited available havail hcard outer hist bottom hp hq hb hmin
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
    intro A p q a b c k visited available havail hcard outer hist bottom hp hq hb hmin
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
    have hmem : (A,rhs) ∈ available := havail A rhs hr hnot
    have hprele : pre.length ≤ rhs.length := by
      rw [hrhs]
      simp only [List.length_append, List.length_cons]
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
    have hright : u.length ≤ (∑ p ∈ available.erase (A,rhs), p.2.length) * max κ 1 := by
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
        apply ih C (p ++ l) (r ++ q) u v (c + nL + nR + 1) k' (insert A visited) (available.erase (A,rhs))
        · intro B rs hR hB
          have hn : B ∉ visited := fun hm => hB (Finset.mem_insert_of_mem hm)
          have hne : (B,rs) ≠ (A,rhs) := by
            intro he
            have he' : B = A := congrArg Prod.fst he
            subst B
            exact hB (Finset.mem_insert_self _ _)
          exact Finset.mem_erase.mpr ⟨hne,havail B rs hR hn⟩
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
    have hsum : (∑ p ∈ available.erase (A,rhs), p.2.length) + rhs.length =
        ∑ p ∈ available, p.2.length := Finset.sum_erase_add _ _ hmem
    rw [ha, List.length_append, ← hsum, Nat.add_mul]
    omega


theorem general_kernel_production_budget [Fintype N] [DecidableEq N] [DecidableEq α]
    (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α)) (hK : SoundPrefixedPoint R I
      (fun A => closure (grammarLanguage R I) (K A)))
    (Rword T T₀ : Word α)
    (hc : CaptureCondition (grammarLanguage R I) Rword T T₀)
    (κ : Nat) (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (P : Finset (N × List (MixedSymbol N α)))
    (hP : ∀ A rhs, R A rhs → (A,rhs) ∈ P)
    (hf : (grammarLanguage R I).Finite) :
    Rword.length ≤ (∑ p ∈ P, p.2.length) * max κ 1 := by
  classical
  by_cases hT : T = []
  · subst T
    by_cases hR : Rword = []
    · simp [hR]
    have hw : Rword ∈ grammarLanguage R I := by
      simpa using ((hc Rword).mpr rfl).1
    obtain ⟨A,hA,hgen⟩ := hw
    have hcap := grammar_kernel_capture R I K hK Rword [] T₀ [] Rword [] A
      hc (by simp) (by simpa using ReachingContext.root (R := R) A hA) hgen
    obtain ⟨k,⟨rhs,hr,d⟩,_⟩ := minimum_node_cost R A Rword hgen
    have hrhs : rhs ≠ [] := by
      intro he
      subst rhs
      exact hR (costDerives_realizes R _ (leastClosed_closed R) d)
    have hpos : 0 < rhs.length := List.length_pos_iff.mpr hrhs
    have hsum : rhs.length ≤ ∑ p ∈ P, p.2.length :=
      Finset.single_le_sum (f := fun p => p.2.length) (fun _ _ => Nat.zero_le _) (hP A rhs hr)
    have h1 : 1 ≤ ∑ p ∈ P, p.2.length := by omega
    calc
      Rword.length ≤ κ := hκ A Rword hcap
      _ ≤ max κ 1 := Nat.le_max_left _ _
      _ = 1 * max κ 1 := by simp
      _ ≤ (∑ p ∈ P, p.2.length) * max κ 1 := Nat.mul_le_mul_right _ h1
  · obtain ⟨root,hroot,hw⟩ := ((hc Rword).mpr rfl).1
    obtain ⟨k,d,hmin⟩ := minimum_node_cost R root (Rword ++ T) hw
    apply boundary_production_budget R I K hK Rword T T₀ hc κ hκ hf root hroot
      (Fintype.card N) root [] [] Rword T 0 k ∅ P
    · intro A rhs hr _
      exact hP A rhs hr
    · simp
    · exact CostContext.root
    · exact ancestorHistory_empty R root
    · exact d
    · simp
    · simp
    · exact hT
    · intro j hj
      simpa only [Nat.zero_add] using hmin j hj

end KuriyamaMathlib
