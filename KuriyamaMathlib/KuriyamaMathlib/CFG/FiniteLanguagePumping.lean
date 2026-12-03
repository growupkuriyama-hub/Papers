import KuriyamaMathlib.CFG.CostDerivation

/-! Pumping through genuine reaching contexts. A finite language excludes
a productive reachable self-context of positive terminal length. This is
the positive-growth half of the minimal-tree no-repeat argument in 09. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

def LocalContext (R : MixedRules N α) (A B : N) (p q : Word α) : Prop :=
  ReachingContext R {A} B p q

theorem localContext_plug (R : MixedRules N α) {A B : N}
    {p q x : Word α} (h : LocalContext R A B p q)
    (hx : x ∈ LeastClosedLanguage R B) :
    p ++ x ++ q ∈ LeastClosedLanguage R A := by
  have hw := reaching_context_sound R ({A} : Set N)
    (LeastClosedLanguage R) (leastClosed_spp R {A}) h x hx
  rcases hw with ⟨C, hC, hw⟩
  have he : C = A := hC
  simpa only [he] using hw

def pumpWord (l r y : Word α) : Nat → Word α
  | 0 => y
  | n + 1 => l ++ pumpWord l r y n ++ r

theorem pumpWord_length (l r y : Word α) (n : Nat) :
    (pumpWord l r y n).length = n * (l.length + r.length) + y.length := by
  induction n with
  | zero => simp [pumpWord]
  | succ n ih =>
    simp only [pumpWord, List.length_append, ih, Nat.succ_mul]
    omega

theorem localContext_pump (R : MixedRules N α) {A : N}
    {l r y : Word α} (h : LocalContext R A A l r)
    (hy : y ∈ LeastClosedLanguage R A) (n : Nat) :
    pumpWord l r y n ∈ LeastClosedLanguage R A := by
  induction n with
  | zero => exact hy
  | succ n ih => exact localContext_plug R h ih

theorem bounded_reachable_loop_empty (R : MixedRules N α) (I : Set N)
    (A : N) (p q l r y : Word α)
    (hReach : ReachingContext R I A p q)
    (hLoop : LocalContext R A A l r)
    (hy : y ∈ LeastClosedLanguage R A)
    (B : Nat) (hBound : ∀ w ∈ grammarLanguage R I, w.length ≤ B) :
    l = [] ∧ r = [] := by
  have hp := localContext_pump R hLoop hy (B + 1)
  have hw := reaching_context_sound R I _ (leastClosed_spp R I)
    hReach _ hp
  have hb := hBound _ hw
  simp only [List.length_append, pumpWord_length] at hb
  have hzero : l.length + r.length = 0 := by
    by_contra hne
    have hge : 1 ≤ l.length + r.length := by omega
    have hmul := Nat.mul_le_mul_left (B + 1) hge
    rw [Nat.mul_one] at hmul
    omega
  have hl : l.length = 0 := by omega
  have hr : r.length = 0 := by omega
  exact ⟨List.length_eq_zero_iff.mp hl, List.length_eq_zero_iff.mp hr⟩

theorem finite_language_length_bound (L : Set (Word α)) (hf : L.Finite) :
    ∃ B : Nat, ∀ w ∈ L, w.length ≤ B := by
  classical
  refine ⟨hf.toFinset.sup List.length, ?_⟩
  intro w hw
  exact Finset.le_sup (f := List.length) (hf.mem_toFinset.mpr hw)

theorem finite_reachable_loop_empty (R : MixedRules N α) (I : Set N)
    (A : N) (p q l r y : Word α)
    (hReach : ReachingContext R I A p q)
    (hLoop : LocalContext R A A l r)
    (hy : y ∈ LeastClosedLanguage R A)
    (hf : (grammarLanguage R I).Finite) :
    l = [] ∧ r = [] := by
  rcases finite_language_length_bound _ hf with ⟨B, hB⟩
  exact bounded_reachable_loop_empty R I A p q l r y hReach hLoop hy B hB

end KuriyamaMathlib
