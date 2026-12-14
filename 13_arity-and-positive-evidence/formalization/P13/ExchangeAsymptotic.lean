import P13.ExchangeComplete
import P13.Arity
import Mathlib.Tactic.Ring

/-! The asymptotic presentation of the Exchange bound in the
December 14 manuscript revision. The exact theorem also accounts
for vacuous small site sets, even when both size allowances vanish. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG

theorem exchange_uniform_envelope (n r N U V : ℕ)
    (h : n≤r+9*r.choose 3*N*(5*U+V+1)^2) :
    n≤(r+225*r.choose 3)*(1+N*(1+U+V)^2) := by
  let W := 1+U+V
  have hW : 5*U+V+1≤5*W := by dsimp [W]; omega
  have hSquare : (5*U+V+1)^2≤(5*W)^2 := Nat.pow_le_pow_left hW _
  calc
    n ≤ r+9*r.choose 3*N*(5*U+V+1)^2 := h
    _ ≤ r+9*r.choose 3*N*(5*W)^2 :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hSquare) _
    _ = r+225*r.choose 3*(N*W^2) := by ring
    _ ≤ r*(1+N*W^2)+225*r.choose 3*(1+N*W^2) := by
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
        (Nat.mul_le_mul_left _ (by omega))
    _ = (r+225*r.choose 3)*(1+N*W^2) := by ring

/-- The corrected manuscript's envelope, with an explicit coefficient
and no restriction on either allowance. Its grammar has a start symbol. -/
theorem exchange_corrected_envelope (n r N U V : ℕ) (hN : 0<N)
    (h : n≤r+9*r.choose 3*N*(5*U+V+1)^2) :
    n≤(r+225*r.choose 3)*N*(U+V+1)^2 := by
  let W := U+V+1
  have hW : 5*U+V+1≤5*W := by dsimp [W]; omega
  have hSq : (5*U+V+1)^2≤(5*W)^2 := Nat.pow_le_pow_left hW _
  have hScale : 0<N*W^2 := Nat.mul_pos hN (Nat.pow_pos (by dsimp [W]; omega))
  calc
    n ≤ r+9*r.choose 3*N*(5*U+V+1)^2 := h
    _ ≤ r+9*r.choose 3*N*(5*W)^2 :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hSq) _
    _ = r+225*r.choose 3*(N*W^2) := by ring
    _ ≤ r*(N*W^2)+225*r.choose 3*(N*W^2) :=
      Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hScale) _
    _ = (r+225*r.choose 3)*N*W^2 := by ring

theorem exchange_positive_envelope (n r N U V : ℕ) (hN : 0<N) (hUV : 0<U+V)
    (h : n≤r+9*r.choose 3*N*(5*U+V+1)^2) :
    n≤(r+324*r.choose 3)*N*(U+V)^2 := by
  let W := U+V
  have hW : 5*U+V+1≤6*W := by dsimp [W]; omega
  have hSquare : (5*U+V+1)^2≤(6*W)^2 := Nat.pow_le_pow_left hW _
  have hScale : 0<N*W^2 := Nat.mul_pos hN (Nat.pow_pos hUV)
  calc
    n ≤ r+9*r.choose 3*N*(5*U+V+1)^2 := h
    _ ≤ r+9*r.choose 3*N*(6*W)^2 :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hSquare) _
    _ = r+324*r.choose 3*(N*W^2) := by ring
    _ ≤ r*(N*W^2)+324*r.choose 3*(N*W^2) :=
      Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hScale) _
    _ = (r+324*r.choose 3)*N*W^2 := by ring

def singleSiteGrammar : BinaryCFG Unit Unit where
  initial := Set.univ
  terminal := fun _ _ => True
  single := fun _ _ => False
  pair := fun _ _ _ => False

def singleSiteWord : PosWord Unit :=
  ⟨FreeMonoid.of Unit.unit,by
    intro h
    have hh := congrArg FreeMonoid.length h
    simp at hh⟩

local instance : Semigroup Unit where
  mul _ _ := ()
  mul_assoc _ _ _ := rfl

def singleSiteTyping : PosWord Unit →ₙ* Unit :=
  ⟨fun _ => (),fun _ _ => rfl⟩

theorem singleSiteGrammar_lang : singleSiteGrammar.lang={singleSiteWord.val} := by
  ext w
  constructor
  · rintro ⟨X,_,p,rfl⟩
    cases p with
    | leaf => rfl
    | unit h _ => contradiction
    | fork h _ _ => contradiction
  · rintro (rfl : w=singleSiteWord.val)
    exact ⟨(),Set.mem_univ _,Parse.leaf (show singleSiteGrammar.terminal () () from True.intro),rfl⟩

/-- With one site, all three conditions of Exchange allow zero span
and both zero allowances. This rules out the unqualified uniform
inequality without an additive constant or a positivity convention. -/
theorem single_site_vacuity :
    let L := singleSiteGrammar.lang
    let s := singleSiteTyping
    let a := singleSiteWord
    let q := (fun _ : Fin 1 => (0 : ℕ))
    SubOne L s ∧ s a*s a=s a ∧ StrictMono q ∧
    (∀ i j, q j-q i≤(0 : ℕ)) ∧
    (∀ j k : ℕ, 0<j → j<k → k≤3*0 → ∀ l r : Word Unit,
      ¬(l*a.val^j*r∈L ∧ l*a.val^k*r∈L)) ∧
    (∀ f : Fin (siteQuota Unit) ↪o Fin 1, Nonempty (DisplayWitness s a a q 0 f L)) ∧
    (∀ i j, i<j → ∃ l r : Word Unit, l.length+r.length≤0 ∧ l*a.val^(2*(q j-q i))*a.val*r∈L) ∧
    (∀ K : ℕ, ¬ (1 : ℕ)≤K*(Fintype.card Unit)*(0+0)^2) := by
  have hOne : ∀ i j : Fin 1,¬i<j := fun i j h => (lt_irrefl _) (Subsingleton.elim j i ▸ h)
  refine ⟨?_,rfl,fun _ _ h => (hOne _ _ h).elim,fun _ _ => by simp,?_,?_,?_,?_⟩
  · rw [singleSiteGrammar_lang]
    exact subOne_singleton _ _
  · intro j k hj hjk hk
    omega
  · intro f
    have he := Fintype.card_le_of_injective f f.injective
    simp [Fintype.card_fin,siteQuota] at he
  · intro i j h
    exact (hOne i j h).elim
  · intro K
    simp

end P13.OneHole
