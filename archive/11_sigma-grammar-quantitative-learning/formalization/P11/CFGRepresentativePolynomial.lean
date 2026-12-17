import P11.CFGDirectRepresentative

/-! A uniform polynomial majorant for the assembled representative
length. All grammar-independent parameters and loop ranges are held
constant before taking the bound in N and T. -/

namespace P11.FixedTyping.AlignedBlocks

open scoped BigOperators
open BinaryCFG BinaryCFG.LiteralExtension

def PolynomialBound (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ n t, f n t ≤ c * (n+t+1)^d

private theorem pb_const (x : ℕ) : PolynomialBound (fun _ _ => x) :=
  ⟨x,0,by simp⟩
private theorem pb_labels : PolynomialBound (fun n _ => n) :=
  ⟨1,1,by intro n t; simp; omega⟩
private theorem pb_thickness : PolynomialBound (fun _ t => t) :=
  ⟨1,1,by intro n t; simp; omega⟩

private theorem pb_add {f g : ℕ → ℕ → ℕ} (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun n t => f n t + g n t) := by
  obtain ⟨c,d,hf⟩ := hf
  obtain ⟨a,b,hg⟩ := hg
  refine ⟨c+a,d+b,fun n t => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add
    ((hf n t).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
    ((hg n t).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))

private theorem pb_mul {f g : ℕ → ℕ → ℕ} (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun n t => f n t * g n t) := by
  obtain ⟨c,d,hf⟩ := hf
  obtain ⟨a,b,hg⟩ := hg
  refine ⟨c*a,d+b,fun n t => ?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact Nat.mul_le_mul (hf n t) (hg n t)

private theorem pb_pow {f : ℕ → ℕ → ℕ} (e : ℕ) (hf : PolynomialBound f) :
    PolynomialBound (fun n t => f n t ^ e) := by
  obtain ⟨c,d,hf⟩ := hf
  refine ⟨c^e,d*e,fun n t => ?_⟩
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (hf n t) e

private theorem pb_max {f g : ℕ → ℕ → ℕ} (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun n t => max (f n t) (g n t)) := by
  obtain ⟨c,d,h⟩ := pb_add hf hg
  exact ⟨c,d,fun n t => (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)).trans (h n t)⟩

private theorem pb_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℕ → ℕ}
    (hf : ∀ i, PolynomialBound (f i)) : PolynomialBound (fun n t => ∑ i ∈ s, f i n t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pb_const 0
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using pb_add (hf a) ih

private theorem pb_short_code (B : ℕ) {p u t n e : ℕ → ℕ → ℕ}
    (hp : PolynomialBound p) (hu : PolynomialBound u) (ht : PolynomialBound t)
    (hn : PolynomialBound n) (he : PolynomialBound e) :
    PolynomialBound (fun x y => SharedSentinels.representativeCost B
      (p x y) (u x y) (t x y) (n x y) (e x y)) := by
  let l := fun x y => (B+2)*(2*u x y)+(B+1)*(2*n x y*t x y)+2*p x y
  let f := fun x y => n x y*(B^2*(B*p x y)^B+2*p x y)*l x y+(B*(B*p x y)^B+2*p x y)
  let R := fun x y => 4+n x y*(e x y+4*p x y+n x y*l x y+f x y+1)^2*(n x y*l x y+1)^2*(n x y+1)
  have hp2 := pb_mul (pb_const 2) hp
  have hpB := pb_pow B (pb_mul (pb_const B) hp)
  have hL : PolynomialBound l :=
    pb_add (pb_add (pb_mul (pb_const (B+2)) (pb_mul (pb_const 2) hu))
      (pb_mul (pb_const (B+1)) (pb_mul (pb_mul (pb_const 2) hn) ht))) hp2
  have hF : PolynomialBound f :=
    pb_add (pb_mul (pb_mul hn (pb_add (pb_mul (pb_const (B^2)) hpB) hp2)) hL)
      (pb_add (pb_mul (pb_const B) hpB) hp2)
  have hnL := pb_mul hn hL
  have hInside := pb_add (pb_add (pb_add (pb_add he (pb_mul (pb_const 4) hp)) hnL) hF)
    (pb_const 1)
  have hR : PolynomialBound R :=
    pb_add (pb_const 4) (pb_mul (pb_mul (pb_mul hn (pb_pow 2 hInside))
      (pb_pow 2 (pb_add hnL (pb_const 1)))) (pb_add hn (pb_const 1)))
  exact pb_add (pb_mul (pb_mul (pb_mul (pb_const (8*B^8)) hp2) hpB) (pb_pow (8*B) hR))
    (pb_mul (pb_const 4) hp)

private theorem pb_sentinels (states r q : ℕ) {n t : ℕ → ℕ → ℕ}
    (hn : PolynomialBound n) (ht : PolynomialBound t) :
    PolynomialBound (fun x y => manySentinelCost states r q (n x y) (t x y)) := by
  have hn2 := pb_add hn (pb_const 2)
  have hU := pb_mul
    (pb_mul (pb_add (pb_mul (pb_const (r-1)) hn) (pb_const 1)) hn2)
    (pb_mul (pb_mul (pb_const (2*q+1)) hn2) ht)
  have hP := pb_mul (pb_mul hn hn2) hU
  exact pb_add (pb_mul (pb_const 2) hP) (pb_sum _ (fun B => pb_short_code B hP hU ht hn (pb_mul hn ht)))

private theorem pb_slice (D E : ℕ) {n t : ℕ → ℕ → ℕ}
    (hn : PolynomialBound n) (ht : PolynomialBound t) :
    PolynomialBound (fun x y => sliceBound D E (n x y) (t x y)) :=
  pb_max (pb_const (4*E)) (pb_mul (pb_add (pb_const 1)
    (pb_mul (pb_mul (pb_const (2*(5*E))) hn) (pb_const (((4*E+4)*D)^2)))) ht)

private theorem pb_raw_slice (alphabet states r D : ℕ) :
    PolynomialBound (fun n t => rawSliceCost alphabet states r D n t) := by
  have hN := pb_labels
  have hT := pb_thickness
  have hSplitN : PolynomialBound (fun n _ => splitLabelCap alphabet D n) :=
    pb_add hN (pb_add (pb_mul hN (pb_const ((2*D+1)^2))) (pb_const (alphabet+D)))
  have hSliceN := pb_mul hSplitN (pb_const ((sliceStateCap alphabet D)^2))
  have hSplitT : PolynomialBound (fun n t => splitThickness D n t) :=
    pb_max (pb_slice 1 D hN hT) (pb_max hT (pb_const D))
  have hSliceT := pb_slice D D hSplitN hSplitT
  have hPieces := pb_const (2 * outsideRunCoverBound (states+1) r)
  exact pb_mul (pb_add (pb_const 1) (pb_mul hPieces (pb_mul hSliceN (pb_const (states+1)))))
    (pb_max (pb_const 1) (pb_sentinels states r (states+1) hSliceN hSliceT))

/-- For a fixed observer, the full numerical certificate constructed
by the outside/inside representative theorem is polynomial in N,T.
We do not identify its degree with the sharper manuscript estimate. -/
theorem allTypesCost_polynomial (alphabet states r D idealSize : ℕ) :
    PolynomialBound (fun N T => allTypesCost alphabet states r D N T idealSize) :=
  pb_mul (pb_add (pb_const 1)
    (pb_mul (pb_const (4*idealSize^2)) (pb_mul pb_labels (pb_const (states+1)))))
    (pb_max pb_thickness (pb_add (pb_mul (pb_const D) (pb_raw_slice alphabet states r D)) (pb_const D)))

private theorem pb_direct_slice (alphabet states r D : ℕ) :
    PolynomialBound (fun n t => directSliceCost alphabet states r D n t) := by
  have hSliceN := pb_mul pb_labels (pb_const ((sliceStateCap alphabet D)^2))
  have hSliceT := pb_slice D D pb_labels pb_thickness
  have hPieces := pb_const (2 * outsideRunCoverBound (states+1) r)
  exact pb_mul (pb_add (pb_const 1) (pb_mul hPieces (pb_mul hSliceN (pb_const (states+1)))))
    (pb_max (pb_const 1) (pb_sentinels states r (states+1) hSliceN hSliceT))

/-- The coarser polynomial certificate now follows the one-product
route. The exact sentinel degree from the appendix is not asserted. -/
theorem directAllTypesCost_polynomial (alphabet states r D idealSize : ℕ) :
    PolynomialBound (fun N T => directAllTypesCost alphabet states r D N T idealSize) :=
  pb_mul (pb_add (pb_const 1)
    (pb_mul (pb_const (4*idealSize^2)) (pb_mul pb_labels (pb_const (states+1)))))
    (pb_max pb_thickness (pb_add (pb_mul (pb_const D) (pb_direct_slice alphabet states r D)) (pb_const D)))

open FreeMonoid

/-- A single polynomial bound chosen before the positive binary
grammar, stated without any finite-forest premise. -/
theorem polynomial_representatives_of_bad_fibres {A S : Type*} [Fintype A]
    [Semigroup S] [Fintype S] [DecidableEq S] [Nonempty S]
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (hF : ∀ (e : S) (he : e*e=e),
      ¬(letI := Corner.monoid e he; ∀ x : Corner e, IsUnit x) → CommFibre s e) :
    ∃ c d : ℕ, ∀ {N : Type*} [Fintype N] (G : BinaryCFG N A),
      PositiveWordSubst G.lang s → (∀ {X}, G.Parse X → G.Reach X) →
      ∀ T, 1≤T → HasShort G T → ∀ {X} (p : G.Parse X),
      ∃ w : List A, w≠[] ∧ w.length≤c*(Fintype.card N+T+1)^d ∧
        extendTyping s (ofList w)=extendTyping s (ofList p.yield) ∧
        WordDist G.lang (ofList p.yield) (ofList w) := by
  obtain ⟨K,r,D,_,_,hrep⟩ := direct_all_type_representatives_of_bad_fibres s onto hF
  obtain ⟨c,d,hpoly⟩ := directAllTypesCost_polynomial (Fintype.card A) (Fintype.card S) r D (Nat.card K.carrier)
  refine ⟨c,d,?_⟩
  intro N _ G hSub hRed T hT hShort X p
  obtain ⟨w,hw,hlen,hval,hdist⟩ := hrep G hSub hRed T hT hShort p
  exact ⟨w,hw,hlen.trans (hpoly _ _),hval,hdist⟩

end P11.FixedTyping.AlignedBlocks
