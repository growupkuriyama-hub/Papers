import P13.ForestClassCharge
import P13.ForestHomogeneous

/-! Repeated cut colours select a genuinely homogeneous middle
interval: its first atom fixes the right class, its last atom
fixes the left class. The middle of any row of equal cuts has
a forest charged to the elements of precisely that cut class. -/
namespace P13.OneHole.ForestGreen

open P13.OneHole.ForestCut
variable {M : Type*} [Monoid M] [Fintype M]

noncomputable def colour (w : ℕ→ℕ→M) (i : ℕ) : Finset M := by
  classical
  exact cutClass (w (i-1) i) (w i (i+1))

theorem colour_exact {w : ℕ→ℕ→M} {i : ℕ} {e : M} :
    e∈colour w i ↔ SameLeft e (w (i-1) i) ∧ SameRight e (w i (i+1)) :=
  mem_cutClass

omit [Fintype M] in
private theorem sameRight_refl (a : M) : SameRight a a :=
  ⟨⟨1,(mul_one _).symm⟩,⟨1,(mul_one _).symm⟩⟩

omit [Fintype M] in
private theorem sameLeft_refl (a : M) : SameLeft a a :=
  ⟨⟨1,(one_mul _).symm⟩,⟨1,(one_mul _).symm⟩⟩

variable (w : ℕ→ℕ→M) (n : ℕ) (a : M)


theorem colour_nonempty
    (hJ : ∀ i j,i < j → j ≤ n → SameJ (w i j) a)
    {i : ℕ} (hi : 0 < i) (hin : i < n) :
    (colour w i).Nonempty := by
  have h1 := hJ (i-1) i (by omega) hin.le
  have h2 := hJ i (i+1) (by omega) (by omega)
  exact cutClass_nonempty ⟨green_trans h1.1 h2.2,green_trans h2.1 h1.2⟩

theorem interval_endpoint_classes
    (hJ : ∀ i j,i < j → j ≤ n → SameJ (w i j) a)
    (hMul : ∀ i j k,i < j → j < k → k ≤ n → w i k=w i j*w j k)
    {i j : ℕ} (hi : i < j) (hj : j ≤ n) :
    SameLeft (w i j) (w (j-1) j) ∧ SameRight (w i j) (w i (i+1)) := by
  have hI := hJ i j hi hj
  by_cases h : j=i+1
  · subst j
    rw [show i+1-1=i by omega]
    exact ⟨sameLeft_refl _,sameRight_refl _⟩
  · have hF := hJ i (i+1) (by omega) (by omega)
    have hL := hJ (j-1) j (by omega) hj
    exact ⟨left_stable_cut ⟨w i (j-1),hMul i (j-1) j (by omega) (by omega) hj⟩
        (green_trans hL.1 hI.2),
      right_stable_cut ⟨w (i+1) j,hMul i (i+1) j (by omega) (by omega) hj⟩
        (green_trans hF.1 hI.2)⟩

theorem equal_colour_interval
    (hJ : ∀ i j,i < j → j ≤ n → SameJ (w i j) a)
    (hMul : ∀ i j k,i < j → j < k → k ≤ n → w i k=w i j*w j k)
    {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j < n)
    (h : colour w i=colour w j) : w i j∈colour w i := by
  obtain ⟨e,he⟩ := colour_nonempty w n a hJ hi (hij.trans hj)
  have he' : e∈colour w j := h ▸ he
  obtain ⟨hL,hR⟩ := interval_endpoint_classes w n a hJ hMul hij hj.le
  exact colour_exact.mpr ⟨sameLeft_trans hL
    (sameLeft_trans (colour_exact.mp he').1.symm (colour_exact.mp he).1),
    hR⟩

/-- The repeated-class middle has height three times its class size
above the heights already obtained on the consecutive gaps. -/
theorem repeated_colour_middle (r H : ℕ) (hr : 0 < r)
    (hJ : ∀ i j,i < j → j ≤ n → SameJ (w i j) a)
    (hMul : ∀ i j k,i < j → j < k → k ≤ n → w i k=w i j*w j k)
    (c : Fin (r+1)→ℕ) (hc : StrictMono c)
    (hBound : ∀ k,0 < c k ∧ c k < n)
    (hSame : ∀ k,colour w (c k)=colour w (c 0))
    (hAtom : ∀ k : Fin r, OrderedTree w H (c k.castSucc) (c k.succ)) :
    OrderedTree w (H+3*(colour w (c 0)).card) (c 0) (c (Fin.last r)) := by
  let cl := colour w (c 0)
  obtain ⟨e,he⟩ := colour_nonempty w n a hJ (hBound 0).1 (hBound 0).2
  let cut (i : ℕ) := if h : i≤r then c ⟨i,by omega⟩ else c (Fin.last r)
  have hc' (i j : ℕ) (hij : i < j) (hj : j ≤ r) : cut i < cut j := by
    simp only [cut,dif_pos (hij.le.trans hj),dif_pos hj]
    exact hc hij
  have hCut (i : ℕ) (hi : i≤r) : cut i=c ⟨i,by omega⟩ := by simp [cut,hi]
  have hCl (i j : ℕ) (hi : i < j) (hj : j ≤ r) : w (cut i) (cut j)∈cl := by
    have hI : i≤r := hi.le.trans hj
    rw [hCut i hI,hCut j hj]
    have heq := (hSame ⟨i,by omega⟩).trans (hSame ⟨j,by omega⟩).symm
    have hg := equal_colour_interval w n a hJ hMul (hBound ⟨i,by omega⟩).1
      (hc (show (⟨i,by omega⟩ : Fin (r+1)) < ⟨j,by omega⟩ from hi)) (hBound ⟨j,by omega⟩).2 heq
    exact (show w (c ⟨i,by omega⟩) (c ⟨j,by omega⟩)∈colour w (c 0) from hSame ⟨i,by omega⟩ ▸ hg)
  have hClass (x : M) : x∈cl ↔ SameH x e :=
    cutClass_exact he
  have Hmid := homogeneous_forest (fun i j => w (cut i) (cut j)) r e cl hr
    (fun i j k hi hj hk => hMul _ _ _ (hc' i j hi (hj.le.trans hk)) (hc' j k hj hk)
      (by rw [hCut k hk]; exact (hBound _).2.le))
    (fun i j hi hj => (hClass _).mp (hCl i j hi hj)) (fun z => (hClass z).mpr)
  have Htree := graft_tree w cut r H hc'
    (fun k hk => by rw [hCut k hk.le,hCut (k+1) (by omega)]; exact hAtom ⟨k,hk⟩)
    le_rfl Hmid
  rw [hCut 0 (Nat.zero_le _),hCut r le_rfl] at Htree
  exact Htree

end P13.OneHole.ForestGreen
