import P13.OperatorTexts

/-! The revised learning operator consumes a finite candidate-domain
enumeration. A finite reconstruction operator is applied to original
data plus the domain-filtered preimages of the data, not simply to the
image of the data. -/
namespace P13.NativeEnlargedOperator

variable {W H : Type*} [DecidableEq W]

def extra (ψ : W → W) (pool K : Finset W) : Finset W :=
  K ∪ pool.filter (fun w => ψ w ∈ K)

theorem exact_extra (ψ : W → W) (pool K : Finset W) (w : W) :
    w ∈ extra ψ pool K ↔ w ∈ K ∨ (w ∈ pool ∧ ψ w ∈ K) := by
  simp [extra]

variable (ψ : W → W) (pool : Finset W → Finset W)
variable (op : Finset W → H) (lang : H → Set W)
variable (family : Set (Set W))

def enlarged (K : Finset W) : H := op (extra ψ (pool K) K)

private theorem stays_in {L : Set W} (hψ : ∀ w, w ∈ L ↔ ψ w ∈ L)
    {K : Finset W} (hk : (K : Set W) ⊆ L) :
    (extra ψ (pool K) K : Set W) ⊆ L := by
  intro w hw
  rcases (exact_extra ψ _ K w).mp hw with h | ⟨_,h⟩
  · exact hk h
  · exact (hψ w).2 (hk h)

theorem valid (hψ : ∀ L ∈ family, ∀ w, w ∈ L ↔ ψ w ∈ L)
    (hv : OperatorTexts.Valid op lang family) :
    OperatorTexts.Valid (enlarged ψ pool op) lang family := by
  intro K L hL hk
  have h := hv _ L hL (stays_in ψ pool (hψ L hL) hk)
  exact ⟨fun w hw => h.1 ((exact_extra ψ _ K w).2 (.inl hw)), h.2⟩

/-- The supplied domain only needs to contain the old witnesses when
their normalized images have all been observed, not for shorter samples. -/
theorem characteristic {L : Set W} {F : Finset W}
    (hψ : ∀ w, w ∈ L ↔ ψ w ∈ L)
    (hpool : ∀ K : Finset W, F.image ψ ⊆ K → F ⊆ pool K)
    (hF : OperatorTexts.Characteristic op lang L F) :
    OperatorTexts.Characteristic (enlarged ψ pool op) lang L (F.image ψ) := by
  refine ⟨?_, ?_⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    exact (hψ v).1 (hF.1 hv)
  · intro K hFK hKL
    apply hF.2 _ _ (stays_in ψ pool hψ hKL)
    intro w hw
    exact (exact_extra ψ _ K w).2
      (.inr ⟨hpool K hFK hw, hFK (Finset.mem_image.mpr ⟨w,hw,rfl⟩)⟩)


/-- This is the sample transformation's exact cardinality and cost
monotonicity, regardless of collisions under normalization. -/
theorem image_bounds (F : Finset W) (size : W → ℕ)
    (hSize : ∀ w, size (ψ w) = size w) :
    (F.image ψ).card ≤ F.card ∧
      (∑ w∈F.image ψ, (size w+1)) ≤ ∑ w∈F, (size w+1) := by
  refine ⟨Finset.card_image_le,?_⟩
  calc
    _ ≤ ∑ w∈F, (size (ψ w)+1) :=
      Finset.sum_image_le_of_nonneg (f:=fun w => size w+1) (fun _ _ => Nat.zero_le _)
    _ = _ := by simp [hSize]

/-- Quantitative form used for the unbounded-rank operator: the images
lie in a short finite basis, regardless of the old sample's size. -/
theorem image_basis_bounds (F B : Finset W) (size : W → ℕ) (n : ℕ)
    (hSize : ∀ w, size (ψ w) = size w)
    (hF : ∀ w ∈ F, size w ≤ n ∧ ψ w ∈ B) :
    (F.image ψ).card ≤ B.card ∧
      (∑ w∈F.image ψ, (size w+1)) ≤ (n+1)*B.card := by
  have h : ∀ x ∈ F.image ψ, size x ≤ n ∧ x ∈ B := by
    rintro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
    simpa [hSize] using hF w hw
  have hc : (F.image ψ).card ≤ B.card := Finset.card_le_card (fun w hw => (h w hw).2)
  refine ⟨hc, ?_⟩
  calc
    _ ≤ ∑ _w∈F.image ψ, (n+1) := Finset.sum_le_sum (fun w hw => Nat.add_le_add_right (h w hw).1 1)
    _ = (n+1)*(F.image ψ).card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hc

end P13.NativeEnlargedOperator
