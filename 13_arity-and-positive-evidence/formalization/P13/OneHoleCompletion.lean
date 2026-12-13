import P13.OneHolePatternLength
import P13.BinaryRunProduct

/-! The one-hole sufficient direction of the completion theorem
on the positive binary CFG interface. The NFA is the same
epsilon-free automaton used for the higher-arity case. -/
namespace P13.Completion
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.OneHole P13.Observation P13.MCFG

variable {A S T : Type*} [Semigroup S] [Fintype S] [Semigroup T] [Fintype T]

theorem exists_one_completion_bound (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (onto : Function.Surjective t) (C : Tests T) (hFC : RestrictedFibreCondition C t) :
    ∃ U : ℕ, ∀ {N : Type*} [Fintype N] [DecidableEq N] {G : BinaryCFG N A}
      (_ : SubOne G.lang s) {τ : ℕ} (_ : ShortChoice G τ) (_ : 0<τ)
      (pat : List (Atom A T)), FamilyCovered C pat →
      (∃ w∈G.lang, Realizes t pat w) →
      let q := 1+pat.length*(Fintype.card T+1)
      let h := Fintype.card N*q^2
      let H := (2*h+1)*τ
      let P := (2*h+1+Fintype.card N)*τ
      ∃ w∈G.lang, Realizes t pat w ∧
        w.length≤pat.length*(1+U*(H+1+(Fintype.card N^2*P^2)^(allImageRanks S).card)) := by
  classical
  obtain ⟨U,hTotal⟩ := one_hole_pattern_length s t onto C hFC
  refine ⟨U,?_⟩
  intro N _ _ G hSub τ short hτ pat hc hFeasible
  let good (n : ℕ) := ∃ w∈G.lang, Realizes t pat w ∧ w.length=n
  have hGood : ∃ n, good n := by
    obtain ⟨w,hw,he⟩ := hFeasible
    exact ⟨w.length,w,hw,he,rfl⟩
  obtain ⟨w,hw,hReal,hLen⟩ := Nat.find_spec hGood
  have hLeast (v : Word A) (hv : v∈G.lang) (hR : Realizes t pat v) : w.length≤v.length :=
    hLen ▸ Nat.find_min' hGood ⟨v,hv,hR,rfl⟩
  obtain ⟨X,hX,p,hp⟩ := hw
  have hRun := (SlotNFA.accepts_iff_realizes t pat w).mpr hReal
  have hy : p.yield=w.toList := congrArg FreeMonoid.toList hp
  rw [←hy] at hRun
  obtain ⟨u,hu,hULE,hHeight⟩ := BinaryRunProduct.shorter_annotated_parse p hRun
  let w' := FreeMonoid.ofList u.yield
  have hW' : w'∈G.lang := u.mem_lang hX
  have hReal' : Realizes t pat w' := (SlotNFA.accepts_iff_realizes t pat w').mp hu
  have hMin (v : Word A) (hv : v∈G.lang) (hR : Realizes t pat v) : u.yield.length≤v.length := by
    have hOld : p.yield.length=w.length := congrArg FreeMonoid.length hp
    rw [hOld] at hULE
    exact hULE.trans (hLeast v hv hR)
  have hCertified := hTotal u hX hSub short hτ pat hc hReal' hMin
  let Q := 1+pat.length*(Fintype.card T+1)
  let h := Fintype.card N*Q^2
  let H := (2*h+1)*τ
  let P := (2*h+1+Fintype.card N)*τ
  let H₀ := (2*u.height+1)*τ
  let P₀ := (2*u.height+1+Fintype.card N)*τ
  have hh : u.height≤h := by simpa only [h,Q,SlotNFA.card_state] using hHeight
  have hSmall : H₀≤H := Nat.mul_le_mul_right _ (by omega)
  have hBig : P₀≤P := Nat.mul_le_mul_right _ (by omega)
  have hPower : (Fintype.card N^2*P₀^2)^(allImageRanks S).card≤
      (Fintype.card N^2*P^2)^(allImageRanks S).card :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBig _)) _
  refine ⟨w',hW',hReal',?_⟩
  exact hCertified.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_right hSmall 1) hPower)) 1))

end P13.Completion
