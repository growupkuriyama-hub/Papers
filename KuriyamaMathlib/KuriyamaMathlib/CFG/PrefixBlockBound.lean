import KuriyamaMathlib.CFG.KernelCoverBound
import KuriyamaMathlib.CFG.DerivationCut

/-! A block of symbols in a rule lying completely inside the distinguished
prefix contributes at most one kernel-bounded piece per RHS symbol.
All occurrence contexts are built from the given derivation, not assumed. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

theorem rhs_prefix_block_bound (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α)) (hK : SoundPrefixedPoint R I
      (fun A => closure (grammarLanguage R I) (K A)))
    (Rword T T₀ : Word α)
    (hc : CaptureCondition (grammarLanguage R I) Rword T T₀)
    (κ : Nat) (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (A : N) (p q : Word α) (hReach : ReachingContext R I A p q)
    (mid : List (MixedSymbol N α)) :
    ∀ (before after : List (MixedSymbol N α)) (u w v t : Word α),
      R A (before ++ mid ++ after) →
      RhsRealizes (LeastClosedLanguage R) before u →
      RhsRealizes (LeastClosedLanguage R) mid w →
      RhsRealizes (LeastClosedLanguage R) after v →
      p ++ u ++ w ++ t = Rword → v ++ q = t ++ T →
      w.length ≤ mid.length * max κ 1 := by
  induction mid with
  | nil =>
    intro before after u w v t hr hu hw hv hsplit htail
    have he : w = [] := hw
    simp [he]
  | cons s mid ih =>
    intro before after u w v t hr hu hw hv hsplit htail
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
        exact (hκ B x (grammar_kernel_capture R I K hK Rword T T₀
          (p ++ u) x (y ++ t) B hc hsplit' hChild' hx)).trans (Nat.le_max_left κ 1)
    have hr' : R A ((before ++ [s]) ++ mid ++ after) := by
      simpa only [List.append_assoc, List.singleton_append] using hr
    have hu' := rhs_realizes_append (LeastClosedLanguage R) before [s] u x hu hsingle
    have hs' : p ++ (u ++ x) ++ y ++ t = Rword := by
      simpa only [List.append_assoc] using hsplit
    have hylen := ih (before ++ [s]) after (u ++ x) y v t hr' hu' hy hv hs' htail
    simp only [List.length_append, List.length_cons, Nat.succ_mul]
    omega

end KuriyamaMathlib
