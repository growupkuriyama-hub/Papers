import P13.ImageReturn
import Mathlib.Order.Fin.Basic

/-! The numerical end of the one-hole local-period argument. The
strict image-rank decrease itself is the geometric claim and is
an explicit premise of this module. -/
namespace P13.OneHole
open Finset

variable {S : Type*} [Semigroup S] [Fintype S]

noncomputable def possibleImageRanks (e : S) : Finset ℕ := by
  classical
  exact (univ.image (fun x : S => (ImageReturn.image (x : WithOne S)).ncard)).filter
    (fun j => j≤(ImageReturn.image (e : WithOne S)).ncard)

theorem imageRank_mem (e x : S)
    (h : (ImageReturn.image (x : WithOne S)).ncard≤(ImageReturn.image (e : WithOne S)).ncard) :
    (ImageReturn.image (x : WithOne S)).ncard∈possibleImageRanks e := by
  classical
  exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ x),h⟩

/-- There cannot be ℓ+1 strictly descending levels within a set
having ℓ distinct image sizes. The proof uses the cardinality of
the actual set of sizes, not the size of the semigroup. -/
theorem stop_at_image_count (ranks : Finset ℕ) (δ B : ℕ→ℕ) (R : ℕ)
    (hB : Monotone B)
    (hRank : ∀ t≤ranks.card, B t≤R → δ t∈ranks)
    (hDrop : ∀ t<ranks.card, B (t+1)≤R → δ (t+1)<δ t) :
    R < B ranks.card := by
  by_contra h
  have hFit : B ranks.card≤R := by omega
  let row (t : Fin (ranks.card+1)) : ranks :=
    ⟨δ t.val,hRank t.val (by have := t.isLt; omega) ((hB (by have := t.isLt; omega)).trans hFit)⟩
  have hAnti : StrictAnti (fun t : Fin (ranks.card+1) => (row t).val) := by
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro i
    exact hDrop i.val i.isLt ((hB (by have := i.isLt; omega)).trans hFit)
  have hInj : Function.Injective row := fun _ _ he => hAnti.injective (congrArg Subtype.val he)
  have hc := Fintype.card_le_of_injective row hInj
  rw [Fintype.card_fin,Fintype.card_coe] at hc
  omega

def scale (step t : ℕ) : ℕ := 2*step^t

theorem scale_zero (c : ℕ) : scale c 0=2 := by simp [scale]

theorem scale_succ (c t : ℕ) : scale c (t+1)=c*scale c t := by
  simp only [scale,pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem scale_mono {c : ℕ} (hc : 0<c) : Monotone (scale c) :=
  fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc h)

/-- Exact finite bound underlying the O((N²P²)^ℓ) expression. -/
theorem local_period_of_strict_descent {e : S} {R c : ℕ} (hc : 0<c) (δ : ℕ→ℕ)
    (hRank : ∀ t≤(possibleImageRanks e).card, scale c t≤R → δ t∈possibleImageRanks e)
    (hDrop : ∀ t<(possibleImageRanks e).card, scale c (t+1)≤R → δ (t+1)<δ t) :
    R<2*c^(possibleImageRanks e).card :=
  stop_at_image_count (possibleImageRanks e) δ (scale c) R (scale_mono hc) hRank hDrop

end P13.OneHole
