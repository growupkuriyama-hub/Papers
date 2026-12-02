import KuriyamaMathlib.CFG.GeneralKernelLowerBound
import KuriyamaMathlib.CFG.KernelReduction

/-! Paper 09 lem:capture-left (Lemma 6.9 of the IJFCS version).

The capture condition is weakened: besides `R`, a word `y` with
`y T ∈ L` and `y T₀ ∉ L` may exist, provided it does not begin with the
first letter of `R` (it is empty or begins with another letter).  Pieces
of `R` with a nonempty left context are still captured.  The single piece
that starts at the first position of `R` is decomposed along a second
chain (the first child with nonempty yield), so `R` is covered by at most
`2ρ|N|` pieces of length at most `max κ 1`. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

/-- The capture condition of lem:capture-left.  `y.head? = R.head?`
excludes the empty word and every word beginning with another letter. -/
def LeftCaptureCondition (L : Set (Word α)) (R T T₀ : Word α) : Prop :=
  R ++ T ∈ L ∧ R ++ T₀ ∉ L ∧
    ∀ y : Word α, y ++ T ∈ L → y ++ T₀ ∉ L → y.head? = R.head? → y = R

theorem head?_append_of_ne_nil {p : Word α} (y : Word α) (hp : p ≠ []) :
    (p ++ y).head? = p.head? := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a p => rfl

/-- The language-theoretic core of lem:capture-left for a nonempty left
context. -/
theorem kernel_capture_left (L K : Set (Word α)) (R T T₀ p x q₀ : Word α)
    (hc : LeftCaptureCondition L R T T₀) (hp : p ≠ [])
    (hR : p ++ x ++ q₀ = R) (hx : x ∈ closure L K)
    (hreach : ∀ e ∈ K, p ++ e ++ q₀ ++ T ∈ L) :
    x ∈ K := by
  classical
  have hbadx : p ++ x ++ (q₀ ++ T₀) ∉ L := by
    simpa only [← List.append_assoc, hR] using hc.2.1
  have he : ∃ e ∈ K, p ++ e ++ (q₀ ++ T₀) ∉ L := by
    by_contra h
    push_neg at h
    exact hbadx (hx (p, q₀ ++ T₀) (fun e he => h e he))
  rcases he with ⟨e, heK, hebad⟩
  have hhead : (p ++ e ++ q₀).head? = R.head? := by
    rw [← hR]
    simp only [List.append_assoc]
    rw [head?_append_of_ne_nil _ hp, head?_append_of_ne_nil _ hp]
  have hey : p ++ e ++ q₀ = R :=
    hc.2.2 (p ++ e ++ q₀) (hreach e heK)
      (by simpa only [List.append_assoc] using hebad) hhead
  have heq : p ++ e ++ q₀ = p ++ x ++ q₀ := hey.trans hR.symm
  have ex : e = x := List.append_cancel_left (List.append_cancel_right heq)
  simpa only [ex] using heK

theorem grammar_kernel_capture_left (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α)) (hK : SoundPrefixedPoint R I
      (fun A => closure (grammarLanguage R I) (K A)))
    (Rword T T₀ p x q₀ : Word α) (B : N)
    (hc : LeftCaptureCondition (grammarLanguage R I) Rword T T₀)
    (hp : p ≠ [])
    (hsplit : p ++ x ++ q₀ = Rword)
    (hreach : ReachingContext R I B p (q₀ ++ T))
    (hx : x ∈ LeastClosedLanguage R B) :
    x ∈ K B := by
  apply kernel_capture_left (grammarLanguage R I) (K B) Rword T T₀ p x q₀ hc hp hsplit
  · exact leastClosed_subset R hK.1 B hx
  · intro e he
    have h := reaching_context_sound R I _ hK hreach e
      (subset_closure (grammarLanguage R I) (K B) he)
    simpa only [List.append_assoc] using h

/-- `rhs_prefix_block_bound` for the weakened condition: every piece of the
block has a nonempty left context. -/
theorem rhs_prefix_block_bound_left (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α)) (hK : SoundPrefixedPoint R I
      (fun A => closure (grammarLanguage R I) (K A)))
    (Rword T T₀ : Word α)
    (hc : LeftCaptureCondition (grammarLanguage R I) Rword T T₀)
    (κ : Nat) (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (A : N) (p q : Word α) (hReach : ReachingContext R I A p q)
    (mid : List (MixedSymbol N α)) :
    ∀ (before after : List (MixedSymbol N α)) (u w v t : Word α),
      R A (before ++ mid ++ after) →
      RhsRealizes (LeastClosedLanguage R) before u →
      RhsRealizes (LeastClosedLanguage R) mid w →
      RhsRealizes (LeastClosedLanguage R) after v →
      p ++ u ++ w ++ t = Rword → v ++ q = t ++ T → p ++ u ≠ [] →
      w.length ≤ mid.length * max κ 1 := by
  induction mid with
  | nil =>
    intro before after u w v t hr hu hw hv hsplit htail hpu
    have he : w = [] := hw
    simp [he]
  | cons s mid ih =>
    intro before after u w v t hr hu hw hv hsplit htail hpu
    have hprod : w ∈ wordProduct (symbolSet (LeastClosedLanguage R) s)
        (rhsSet (LeastClosedLanguage R) mid) := by
      rw [← rhsSet_cons]
      exact hw
    rcases hprod with ⟨x, hx, y, hy, rfl⟩
    have hRhs : R A (before ++ s :: (mid ++ after)) := by
      simpa only [List.cons_append, List.append_assoc] using hr
    have hrest : RhsRealizes (LeastClosedLanguage R) (mid ++ after) (y ++ v) :=
      rhs_realizes_append _ mid after y v hy hv
    have hsingle : RhsRealizes (LeastClosedLanguage R) [s] x := by
      cases s with
      | inr a =>
        have he : x = [a] := hx
        subst x
        exact ⟨[], rfl, rfl⟩
      | inl B => exact ⟨x, [], by simp, hx, rfl⟩
    have hxlen : x.length ≤ max κ 1 := by
      cases s with
      | inr a =>
        have he : x = [a] := hx
        subst x
        simpa using Nat.le_max_right κ 1
      | inl B =>
        have hChild := ReachingContext.child A B p q u (y ++ v)
          before (mid ++ after) hReach hRhs hu hrest
        have hChild' : ReachingContext R I B (p ++ u) ((y ++ t) ++ T) := by
          have he : (y ++ v) ++ q = (y ++ t) ++ T := by
            simp only [List.append_assoc]
            rw [htail]
          rw [he] at hChild
          exact hChild
        have hsplit' : (p ++ u) ++ x ++ (y ++ t) = Rword := by
          simpa only [List.append_assoc] using hsplit
        exact (hκ B x (grammar_kernel_capture_left R I K hK Rword T T₀
          (p ++ u) x (y ++ t) B hc hpu hsplit' hChild' hx)).trans (Nat.le_max_left κ 1)
    have hr' : R A ((before ++ [s]) ++ mid ++ after) := by
      simpa only [List.append_assoc, List.singleton_append] using hr
    have hu' := rhs_realizes_append (LeastClosedLanguage R) before [s] u x hu hsingle
    have hs' : p ++ (u ++ x) ++ y ++ t = Rword := by
      simpa only [List.append_assoc] using hsplit
    have hpu' : p ++ (u ++ x) ≠ [] := by
      intro h
      apply hpu
      simp only [List.append_eq_nil_iff] at h ⊢
      exact ⟨h.1, h.2.1⟩
    have hylen := ih (before ++ [s]) after (u ++ x) y v t hr' hu' hy hv hs' htail hpu'
    simp only [List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem ancestorHistory_nil (R : MixedRules N α) (root A : N) (p q : Word α) (c : Nat) :
    AncestorHistory R root A p q c (∅ : Finset N) := by
  intro B hB
  simp at hB

/-- The second chain of lem:capture-left: a node at the left end of the
word (empty left context) whose yield lies inside `R`.  Its yield is the
yield of its first child with nonempty yield, followed by pieces with
nonempty left context. -/
theorem left_edge_bound [Fintype N] [DecidableEq N]
    (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α)) (hK : SoundPrefixedPoint R I
      (fun A => closure (grammarLanguage R I) (K A)))
    (Rword T T₀ : Word α)
    (hc : LeftCaptureCondition (grammarLanguage R I) Rword T T₀)
    (κ ρ : Nat) (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ)
    (hf : (grammarLanguage R I).Finite) (root : N) (hroot : root ∈ I) :
    ∀ (fuel : Nat) (A : N) (q x z : Word α) (c k : Nat) (visited : Finset N),
      visited.card + fuel = Fintype.card N →
      CostContext R root A [] q c →
      AncestorHistory R root A [] q c visited →
      NodeCost R A x k →
      x ++ z = Rword → q = z ++ T →
      (∀ j, NodeCost R root (Rword ++ T) j → c + k ≤ j) →
      x.length ≤ ρ * fuel * max κ 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro A q x z c k visited hcard outer hist bottom hx hq hmin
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
    intro A q x z c k visited hcard outer hist bottom hx hq hmin
    by_cases hx0 : x = []
    · subst x
      simp
    have he : [] ++ x ++ q = Rword ++ T := by
      rw [hq, ← hx]
      simp only [List.nil_append, List.append_assoc]
    have hnot := current_not_in_history R I root A hroot [] q x c k
      visited hist bottom hf (fun j hj => hmin j (by simpa only [he] using hj))
    rcases bottom with ⟨rhs, hr, dd⟩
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
    have hpost : post.length + 1 ≤ ρ := by
      have hn := hρ A _ hr'
      simp only [List.length_append, List.length_cons] at hn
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
    have hx1len : x₁.length ≤ ρ * fuel * max κ 1 + max κ 1 := by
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
          (by omega) hctx hhist dChild
          (by rw [hw] at hx; simpa only [List.nil_append, List.append_assoc] using hx)
          (by rw [hq]; simp only [List.append_assoc])
          (by intro j hj; have h := hmin j hj; omega)
        omega
    have hpm := Nat.mul_le_mul_right (max κ 1) hpost
    rw [Nat.add_mul, Nat.one_mul] at hpm
    rw [hw]
    simp only [List.nil_append, List.length_append]
    rw [Nat.mul_succ, Nat.add_mul]
    omega

/-- Bound for the edge piece, as used by the first chain. -/
def EdgeBound (R : MixedRules N α) (root : N) (Rword T : Word α) (E : Nat) : Prop :=
  ∀ (A : N) (q x z : Word α) (c k : Nat),
    CostContext R root A [] q c → NodeCost R A x k → x ++ z = Rword → q = z ++ T →
    (∀ j, NodeCost R root (Rword ++ T) j → c + k ≤ j) → x.length ≤ E

/-- A block of a production at the left end of the word: its first piece
with nonempty yield is charged to the edge bound, the others are
captured. -/
theorem pre_block_edge_bound
    (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α)) (hK : SoundPrefixedPoint R I
      (fun A => closure (grammarLanguage R I) (K A)))
    (Rword T T₀ : Word α)
    (hc : LeftCaptureCondition (grammarLanguage R I) Rword T T₀)
    (κ : Nat) (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (root : N) (hroot : root ∈ I) (E : Nat) (hE : EdgeBound R root Rword T E)
    (A : N) (q : Word α) (c : Nat) (outer : CostContext R root A [] q c)
    (pre after : List (MixedSymbol N α)) (l y : Word α) (nl ny : Nat)
    (hr : R A (pre ++ after)) (dl : CostDerives R pre l nl)
    (dy : CostDerives R after y ny) (z : Word α)
    (hsplit : l ++ z = Rword) (htail : y ++ q = z ++ T)
    (hmin : ∀ j, NodeCost R root (Rword ++ T) j → c + (nl + ny) ≤ j) :
    l.length ≤ pre.length * max κ 1 + E := by
  by_cases hl0 : l = []
  · subst hl0
    simp
  have hpos : 0 < l.length := List.length_pos_iff.mpr hl0
  obtain ⟨pre₀, s₀, post₀, l₀, x₀, r₀, n₀, nX₀, nR₀, hpre, hw, hn, hle, hlt,
    dl₀, dx₀, dr₀⟩ := costDerives_locate R dl 0 hpos
  have hl₀ : l₀ = [] := List.length_eq_zero_iff.mp (by omega)
  subst hl₀
  subst hpre
  have hx₀ : x₀ ≠ [] := by
    intro h
    subst h
    simp at hlt
  have hreach : ReachingContext R I A [] q := by
    simpa using costContext_reach R I outer (ReachingContext.root root hroot)
  have hrA : R A ((pre₀ ++ [s₀]) ++ post₀ ++ after) := by
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hr
  have hu₀ : RhsRealizes (LeastClosedLanguage R) (pre₀ ++ [s₀]) ([] ++ x₀) :=
    rhs_realizes_append _ pre₀ [s₀] [] x₀
      (costDerives_realizes R _ (leastClosed_closed R) dl₀)
      (costDerives_realizes R _ (leastClosed_closed R) dx₀)
  have hsplit' : x₀ ++ (r₀ ++ z) = Rword := by
    rw [hw] at hsplit
    simpa only [List.nil_append, List.append_assoc] using hsplit
  have hr₀ : r₀.length ≤ post₀.length * max κ 1 :=
    rhs_prefix_block_bound_left R I K hK Rword T T₀ hc κ hκ A [] q hreach post₀
      (pre₀ ++ [s₀]) after ([] ++ x₀) r₀ y z hrA hu₀
      (costDerives_realizes R _ (leastClosed_closed R) dr₀)
      (costDerives_realizes R _ (leastClosed_closed R) dy)
      (by simpa only [List.nil_append, List.append_assoc] using hsplit')
      htail (by simpa using hx₀)
  have hx₀len : x₀.length ≤ max κ 1 + E := by
    cases s₀ with
    | inr a =>
      obtain ⟨heq, _⟩ := costDerives_one_terminal R a x₀ nX₀ dx₀
      subst heq
      have hh := Nat.le_max_right κ 1
      simp only [List.length_singleton]
      omega
    | inl B =>
      obtain ⟨k₀, dB, hk₀⟩ := costDerives_one_nonterminal R B x₀ nX₀ dx₀
      have hrB : R A (pre₀ ++ Sum.inl B :: (post₀ ++ after)) := by
        simpa only [List.append_assoc, List.cons_append] using hr
      have ctx := CostContext.child outer hrB dl₀ (costDerives_append R dr₀ dy)
      have hEB := hE B ((r₀ ++ y) ++ q) x₀ (r₀ ++ z) (c + n₀ + (nR₀ + ny) + 1) k₀
        (by simpa only [List.append_nil] using ctx) dB hsplit'
        (by simp only [List.append_assoc, htail])
        (by intro j hj; have h := hmin j hj; omega)
      omega
  rw [hw]
  simp only [List.nil_append, List.length_append, List.length_cons]
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

/-- The first chain of lem:capture-left.  Nodes with empty left context
may charge the edge bound once. -/
theorem boundary_prefix_bound_left [Fintype N] [DecidableEq N] [DecidableEq α]
    (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α)) (hK : SoundPrefixedPoint R I
      (fun A => closure (grammarLanguage R I) (K A)))
    (Rword T T₀ : Word α)
    (hc : LeftCaptureCondition (grammarLanguage R I) Rword T T₀)
    (κ ρ : Nat) (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ)
    (hf : (grammarLanguage R I).Finite) (root : N) (hroot : root ∈ I)
    (E : Nat) (hE : EdgeBound R root Rword T E) :
    ∀ (fuel : Nat) (A : N) (p q a b : Word α) (c k : Nat) (visited : Finset N),
      visited.card + fuel = Fintype.card N →
      CostContext R root A p q c →
      AncestorHistory R root A p q c visited →
      NodeCost R A (a ++ b) k →
      p ++ a = Rword → b ++ q = T → b ≠ [] →
      (∀ j, NodeCost R root (Rword ++ T) j → c + k ≤ j) →
      a.length ≤ ρ * fuel * max κ 1 + (if p = [] then E else 0) := by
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
    have hprele : pre.length + 1 ≤ ρ := by
      have hn := hρ A _ hr'
      simp only [List.length_append, List.length_cons] at hn
      omega
    have hpm := Nat.mul_le_mul_right (max κ 1) hprele
    rw [Nat.add_mul, Nat.one_mul] at hpm
    have hreach : ReachingContext R I A p q := by
      simpa using costContext_reach R I outer (ReachingContext.root root hroot)
    have hright : u.length ≤ ρ * fuel * max κ 1 + (if p ++ l = [] then E else 0) := by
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
        rw [Nat.mul_succ, Nat.add_mul]
        omega
      · rw [if_neg (by simpa using hl0)] at hright
        have hleft := pre_block_edge_bound R I K hK Rword T T₀ hc κ hκ root hroot E hE
          A q c outer pre (s :: post) l (x ++ r) nL (nX + nR) hr' dl
          (costDerives_append R dx dr) u
          (by rw [← hp, ha, List.nil_append]) htail
          (by intro j hj; have h := hmin j hj; omega)
        rw [ha, List.length_append, Nat.mul_succ, Nat.add_mul]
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
      rw [ha, List.length_append, Nat.mul_succ, Nat.add_mul]
      omega

/-- Lemma 6.9 (lem:capture-left), product size: `ρ|N|max(κ,1) ≥ |R|/2`. -/
theorem left_capture_kernel_bound [Fintype N]
    (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α)) (hK : SoundPrefixedPoint R I
      (fun A => closure (grammarLanguage R I) (K A)))
    (Rword T T₀ : Word α)
    (hc : LeftCaptureCondition (grammarLanguage R I) Rword T T₀)
    (hT : T ≠ []) (κ ρ : Nat)
    (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ)
    (hf : (grammarLanguage R I).Finite) :
    Rword.length ≤ 2 * (ρ * Fintype.card N * max κ 1) := by
  classical
  obtain ⟨root, hroot, hw⟩ := hc.1
  obtain ⟨k, d, hmin⟩ := minimum_node_cost R root (Rword ++ T) hw
  have hE : EdgeBound R root Rword T (ρ * Fintype.card N * max κ 1) := by
    intro A q x z c k' ctx node hx hq hmin'
    exact left_edge_bound R I K hK Rword T T₀ hc κ ρ hκ hρ hf root hroot
      (Fintype.card N) A q x z c k' ∅ (by simp) ctx
      (ancestorHistory_nil R root A [] q c) node hx hq hmin'
  have h := boundary_prefix_bound_left R I K hK Rword T T₀ hc κ ρ hκ hρ hf root hroot _ hE
    (Fintype.card N) root [] [] Rword T 0 k ∅ (by simp) CostContext.root
    (ancestorHistory_empty R root) d (by simp) (by simp) hT
    (fun j hj => by simpa only [Nat.zero_add] using hmin j hj)
  rw [if_pos rfl] at h
  omega

/-- Lemma 6.9 for typed kernel presentations under any observer, through
the kernel reduction (Lemma 3.5). -/
theorem left_capture_typed_kernel_bound [Fintype N]
    (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α)) (obs : Word α → M) (τ : N → M)
    (hHom : ∀ A, K A ⊆ fiber obs (τ A))
    (hType : RuleFiberConsistent R obs τ)
    (hK : SoundPrefixedPoint R I
      (fun A => typedClosure (grammarLanguage R I) (K A) obs (τ A)))
    (Rword T T₀ : Word α)
    (hc : LeftCaptureCondition (grammarLanguage R I) Rword T T₀)
    (hT : T ≠ []) (κ ρ : Nat)
    (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ)
    (hf : (grammarLanguage R I).Finite) :
    Rword.length ≤ 2 * (ρ * Fintype.card N * max κ 1) :=
  left_capture_kernel_bound R I K ((typed_kernel_spp_iff R I obs τ K hHom hType).mp hK)
    Rword T T₀ hc hT κ ρ hκ hρ hf

end KuriyamaMathlib
