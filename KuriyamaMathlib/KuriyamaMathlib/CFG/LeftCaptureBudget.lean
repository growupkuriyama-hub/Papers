import KuriyamaMathlib.CFG.LeftCaptureLowerBound
import KuriyamaMathlib.CFG.ProductionBudget

/-! lem:capture-left, total-length half.  The two chains of
`LeftCaptureLowerBound` are charged to sums of right-hand-side lengths of
distinct productions instead of `ρ|N|`, as in `ProductionBudget`.  Each
chain has its own production budget, so `|R| ≤ 2 (Σ_P |rhs|) max(κ,1)`. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
open scoped BigOperators
universe u v
variable {α : Type u} {N : Type v}

theorem left_edge_budget [Fintype N] [DecidableEq N] [DecidableEq α]
    (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α)) (hK : SoundPrefixedPoint R I
      (fun A => closure (grammarLanguage R I) (K A)))
    (Rword T T₀ : Word α)
    (hc : LeftCaptureCondition (grammarLanguage R I) Rword T T₀)
    (κ : Nat) (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (hf : (grammarLanguage R I).Finite) (root : N) (hroot : root ∈ I) :
    ∀ (fuel : Nat) (A : N) (q x z : Word α) (c k : Nat) (visited : Finset N)
      (available : Finset (N × List (MixedSymbol N α))),
      (∀ B rhs, R B rhs → B ∉ visited → (B,rhs) ∈ available) →
      visited.card + fuel = Fintype.card N →
      CostContext R root A [] q c →
      AncestorHistory R root A [] q c visited →
      NodeCost R A x k →
      x ++ z = Rword → q = z ++ T →
      (∀ j, NodeCost R root (Rword ++ T) j → c + k ≤ j) →
      x.length ≤ (∑ p ∈ available, p.2.length) * max κ 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro A q x z c k visited available havail hcard outer hist bottom hx hq hmin
    have he : [] ++ x ++ q = Rword ++ T := by
      rw [hq, ← hx]
      simp only [List.nil_append, List.append_assoc]
    have hnot := current_not_in_history R I root A hroot [] q x c k
      visited hist bottom hf (fun j hj => hmin j (by simpa only [he] using hj))
    have hcount : (insert A visited).card ≤ Fintype.card N := by
      simpa using Finset.card_le_card (Finset.subset_univ (insert A visited))
    have hi : (insert A visited).card = visited.card + 1 := by simp [hnot]
    omega
  | succ fuel ih =>
    intro A q x z c k visited available havail hcard outer hist bottom hx hq hmin
    by_cases hx0 : x = []
    · subst x
      simp
    have he : [] ++ x ++ q = Rword ++ T := by
      rw [hq, ← hx]
      simp only [List.nil_append, List.append_assoc]
    have hnot := current_not_in_history R I root A hroot [] q x c k
      visited hist bottom hf (fun j hj => hmin j (by simpa only [he] using hj))
    rcases bottom with ⟨rhs, hr, dd⟩
    have hmem : (A,rhs) ∈ available := havail A rhs hr hnot
    have hj : 0 < x.length := List.length_pos_iff.mpr hx0
    obtain ⟨pre, s, post, l, x₁, r, nL, nX, nR, hrhs, hw, hk,
      hle, hlt, dl, dx, dr⟩ := costDerives_locate R dd 0 hj
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst hl
    have hx1 : x₁ ≠ [] := by
      intro h
      subst h
      simp at hlt
    have hr' : R A (pre ++ s :: post) := hrhs ▸ hr
    have hpost : post.length + 1 ≤ rhs.length := by
      rw [hrhs]
      simp only [List.length_append, List.length_cons]
      omega
    have hreach : ReachingContext R I A [] q := by
      simpa using costContext_reach R I outer (ReachingContext.root root hroot)
    have hpreR := costDerives_realizes R _ (leastClosed_closed R) dl
    have hsR := costDerives_realizes R _ (leastClosed_closed R) dx
    have hbefore : RhsRealizes (LeastClosedLanguage R) (pre ++ [s]) ([] ++ x₁) :=
      rhs_realizes_append _ pre [s] [] x₁ hpreR hsR
    have hrA : R A ((pre ++ [s]) ++ post ++ []) := by
      simpa only [List.append_assoc, List.singleton_append, List.append_nil] using hr'
    have hrlen : r.length ≤ post.length * max κ 1 :=
      rhs_prefix_block_bound_left R I K hK Rword T T₀ hc κ hκ A [] q hreach post
        (pre ++ [s]) [] ([] ++ x₁) r [] z hrA hbefore
        (costDerives_realizes R _ (leastClosed_closed R) dr) rfl
        (by rw [hw] at hx; simpa only [List.nil_append, List.append_assoc] using hx)
        (by simpa using hq) (by simpa using hx1)
    have hsum : (∑ p ∈ available.erase (A,rhs), p.2.length) + rhs.length =
        ∑ p ∈ available, p.2.length := Finset.sum_erase_add _ _ hmem
    have hx1len : x₁.length ≤ (∑ p ∈ available.erase (A,rhs), p.2.length) * max κ 1 +
        max κ 1 := by
      cases s with
      | inr letter =>
        obtain ⟨heq, _⟩ := costDerives_one_terminal R letter x₁ nX dx
        subst heq
        have hh := Nat.le_max_right κ 1
        simp only [List.length_singleton]
        omega
      | inl C =>
        obtain ⟨k', dChild, hnX⟩ := costDerives_one_nonterminal R C x₁ nX dx
        have hi : (insert A visited).card = visited.card + 1 := by simp [hnot]
        have hctx : CostContext R root C [] (r ++ q) (c + nL + nR + 1) := by
          simpa only [List.append_nil] using CostContext.child outer hr' dl dr
        have hhist : AncestorHistory R root C [] (r ++ q) (c + nL + nR + 1)
            (insert A visited) := by
          simpa only [List.append_nil] using
            ancestorHistory_child R root A C [] q [] r c nL nR pre post visited
              outer hist hr' dl dr
        have h := ih C (r ++ q) x₁ (r ++ z) (c + nL + nR + 1) k' (insert A visited)
          (available.erase (A,rhs))
          (by
            intro B rs hR hB
            have hn : B ∉ visited := fun hm => hB (Finset.mem_insert_of_mem hm)
            have hne : (B,rs) ≠ (A,rhs) := by
              intro he
              have he' : B = A := congrArg Prod.fst he
              subst B
              exact hB (Finset.mem_insert_self _ _)
            exact Finset.mem_erase.mpr ⟨hne,havail B rs hR hn⟩)
          (by omega) hctx hhist dChild
          (by rw [hw] at hx; simpa only [List.nil_append, List.append_assoc] using hx)
          (by rw [hq]; simp only [List.append_assoc])
          (by intro j hj; have h := hmin j hj; omega)
        omega
    have hpm := Nat.mul_le_mul_right (max κ 1) hpost
    rw [Nat.add_mul, Nat.one_mul] at hpm
    rw [hw]
    simp only [List.nil_append, List.length_append]
    rw [← hsum, Nat.add_mul]
    omega

theorem boundary_prefix_budget_left [Fintype N] [DecidableEq N] [DecidableEq α]
    (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α)) (hK : SoundPrefixedPoint R I
      (fun A => closure (grammarLanguage R I) (K A)))
    (Rword T T₀ : Word α)
    (hc : LeftCaptureCondition (grammarLanguage R I) Rword T T₀)
    (κ : Nat) (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (hf : (grammarLanguage R I).Finite) (root : N) (hroot : root ∈ I)
    (E : Nat) (hE : EdgeBound R root Rword T E) :
    ∀ (fuel : Nat) (A : N) (p q a b : Word α) (c k : Nat) (visited : Finset N)
      (available : Finset (N × List (MixedSymbol N α))),
      (∀ B rhs, R B rhs → B ∉ visited → (B,rhs) ∈ available) →
      visited.card + fuel = Fintype.card N →
      CostContext R root A p q c →
      AncestorHistory R root A p q c visited →
      NodeCost R A (a ++ b) k →
      p ++ a = Rword → b ++ q = T → b ≠ [] →
      (∀ j, NodeCost R root (Rword ++ T) j → c + k ≤ j) →
      a.length ≤ (∑ p ∈ available, p.2.length) * max κ 1 + (if p = [] then E else 0) := by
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
    have hprele : pre.length + 1 ≤ rhs.length := by
      rw [hrhs]
      simp only [List.length_append, List.length_cons]
      omega
    have hpm := Nat.mul_le_mul_right (max κ 1) hprele
    rw [Nat.add_mul, Nat.one_mul] at hpm
    have hsum : (∑ p ∈ available.erase (A,rhs), p.2.length) + rhs.length =
        ∑ p ∈ available, p.2.length := Finset.sum_erase_add _ _ hmem
    have hreach : ReachingContext R I A p q := by
      simpa using costContext_reach R I outer (ReachingContext.root root hroot)
    have hright : u.length ≤ (∑ p ∈ available.erase (A,rhs), p.2.length) * max κ 1 +
        (if p ++ l = [] then E else 0) := by
      cases s with
      | inr letter =>
        obtain ⟨heq, _⟩ := costDerives_one_terminal R letter x nX dx
        have hh : u.length + v.length = 1 := by
          have hl := congrArg List.length (hx.symm.trans heq)
          simpa using hl
        have hpos : 0 < v.length := List.length_pos_iff.mpr hv
        have hu : u.length = 0 := by omega
        rw [hu]
        exact Nat.zero_le _
      | inl C =>
        obtain ⟨k', dChild, hnX⟩ := costDerives_one_nonterminal R C x nX dx
        have dChild' : NodeCost R C (u ++ v) k' := by simpa only [hx] using dChild
        have hi : (insert A visited).card = visited.card + 1 := by simp [hnot]
        apply ih C (p ++ l) (r ++ q) u v (c + nL + nR + 1) k' (insert A visited)
          (available.erase (A,rhs))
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
    have htail : (x ++ r) ++ q = u ++ T := by
      rw [← hq, hx, hba]
      simp only [List.append_assoc]
    by_cases hp0 : p = []
    · subst hp0
      rw [if_pos rfl]
      by_cases hl0 : l = []
      · subst hl0
        rw [if_pos (show ([] : Word α) ++ [] = [] from rfl)] at hright
        rw [ha]
        simp only [List.nil_append]
        rw [← hsum, Nat.add_mul]
        omega
      · rw [if_neg (by simpa using hl0)] at hright
        have hleft := pre_block_edge_bound R I K hK Rword T T₀ hc κ hκ root hroot E hE
          A q c outer pre (s :: post) l (x ++ r) nL (nX + nR) hr' dl
          (costDerives_append R dx dr) u
          (by rw [← hp, ha, List.nil_append]) htail
          (by intro j hj; have h := hmin j hj; omega)
        rw [ha, List.length_append, ← hsum, Nat.add_mul]
        omega
    · rw [if_neg hp0]
      rw [if_neg (by intro h; exact hp0 (List.append_eq_nil_iff.mp h).1)] at hright
      have hleft : l.length ≤ pre.length * max κ 1 := by
        apply rhs_prefix_block_bound_left R I K hK Rword T T₀ hc κ hκ A p q hreach
          pre [] (s :: post) [] l (x ++ r) u
        · simpa using hr'
        · rfl
        · exact costDerives_realizes R _ (leastClosed_closed R) dl
        · have h := costDerives_realizes R _ (leastClosed_closed R)
            (costDerives_append R dx dr)
          simpa using h
        · simpa only [List.append_nil, List.append_assoc, ← ha] using hp
        · exact htail
        · simpa using hp0
      rw [ha, List.length_append, ← hsum, Nat.add_mul]
      omega

/-- lem:capture-left, production budget: `|R| ≤ 2 (Σ_P |rhs|) max(κ,1)`
for any finite set `P` containing the productions. -/
theorem left_capture_production_budget [Fintype N] [DecidableEq N] [DecidableEq α]
    (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α)) (hK : SoundPrefixedPoint R I
      (fun A => closure (grammarLanguage R I) (K A)))
    (Rword T T₀ : Word α)
    (hc : LeftCaptureCondition (grammarLanguage R I) Rword T T₀)
    (hT : T ≠ []) (κ : Nat) (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (P : Finset (N × List (MixedSymbol N α)))
    (hP : ∀ A rhs, R A rhs → (A,rhs) ∈ P)
    (hf : (grammarLanguage R I).Finite) :
    Rword.length ≤ 2 * ((∑ p ∈ P, p.2.length) * max κ 1) := by
  obtain ⟨root, hroot, hw⟩ := hc.1
  obtain ⟨k, d, hmin⟩ := minimum_node_cost R root (Rword ++ T) hw
  have hE : EdgeBound R root Rword T ((∑ p ∈ P, p.2.length) * max κ 1) := by
    intro A q x z c k' ctx node hx hq hmin'
    exact left_edge_budget R I K hK Rword T T₀ hc κ hκ hf root hroot
      (Fintype.card N) A q x z c k' ∅ P (fun B rs hr _ => hP B rs hr) (by simp) ctx
      (ancestorHistory_nil R root A [] q c) node hx hq hmin'
  have h := boundary_prefix_budget_left R I K hK Rword T T₀ hc κ hκ hf root hroot _ hE
    (Fintype.card N) root [] [] Rword T 0 k ∅ P (fun B rs hr _ => hP B rs hr) (by simp)
    CostContext.root (ancestorHistory_empty R root) d (by simp) (by simp) hT
    (fun j hj => by simpa only [Nat.zero_add] using hmin j hj)
  rw [if_pos rfl] at h
  omega

end KuriyamaMathlib
