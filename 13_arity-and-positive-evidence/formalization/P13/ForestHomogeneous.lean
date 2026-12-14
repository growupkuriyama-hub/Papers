import P13.ForestPalette
import P13.ForestGreenStability

/-! Reusable inner stage of the finite-semigroup factorization proof:
construct the bounded forest of a homogeneous list of cuts, and
graft the already verified forests of its individual factors. -/
namespace P13.OneHole.ForestCut

variable {V : Type*} [Semigroup V]

theorem OrderedTree.raiseBy {v : ℕ→ℕ→V} {h i j : ℕ}
    (tree : OrderedTree v h i j) (extra : ℕ) : OrderedTree v (h+extra) i j := by
  induction extra with
  | zero => exact tree
  | succ extra ih => exact ih.raise

theorem graft_tree (v : ℕ→ℕ→V) (cut : ℕ→ℕ) (n base : ℕ)
    (hc : ∀ i j,i<j → j≤n → cut i<cut j)
    (hAtom : ∀ a,a<n → OrderedTree v base (cut a) (cut (a+1)))
    {i j height : ℕ} (hj : j≤n)
    (tree : OrderedTree (fun l r => v (cut l) (cut r)) height i j) :
    OrderedTree v (base+height) (cut i) (cut j) := by
  induction height generalizing i j with
  | zero =>
    have hi : j=i+1 := tree
    subst j
    simpa only [Nat.add_zero] using hAtom i (by omega)
  | succ h ih =>
    change j=i+1 ∨ ∃ _ _, _ at tree
    rcases tree with hLeaf|⟨r,c,hr,hi,hEnd,hParts,hId⟩
    · subst j
      exact (hAtom i (by omega)).raiseBy (h+1)
    · have hm : StrictMono c := Fin.strictMono_iff_lt_succ.mpr (fun k => (hParts k).1)
      have hn (k : Fin r) : c k.succ≤n :=
        (hm.monotone (Fin.le_last _)).trans (hEnd ▸ hj)
      refine .inr ⟨r,cut ∘ c,hr,congrArg cut hi,congrArg cut hEnd,?_,hId⟩
      intro k
      exact ⟨hc _ _ (hParts k).1 (hn k),ih (hn k) (hParts k).2⟩

/-- Transfer a tree between valuations that agree on the interval
containing every node. -/
theorem congr_inside {u v : ℕ→ℕ→V} {height i j : ℕ}
    (h : OrderedTree u height i j)
    (agree : ∀ l r,i≤l → l<r → r≤j → u l r=v l r) :
    OrderedTree v height i j := by
  induction height generalizing i j with
  | zero => exact h
  | succ height ih =>
    change j=i+1 ∨ ∃ _ _, _ at h ⊢
    rcases h with hl|⟨r,c,hr,hi,hj,hPart,hId⟩
    · exact .inl hl
    · have hm : StrictMono c := Fin.strictMono_iff_lt_succ.mpr (fun k => (hPart k).1)
      have l (k : Fin r) : i≤c k.castSucc := hi ▸ hm.monotone (Fin.zero_le _)
      have r' (k : Fin r) : c k.succ≤j := hj ▸ hm.monotone (Fin.le_last _)
      refine .inr ⟨r,c,hr,hi,hj,?_,?_⟩
      · intro k
        exact ⟨(hPart k).1,ih (hPart k).2 (fun a b ha hab hb => agree a b ((l k).trans ha) hab (hb.trans (r' k)))⟩
      · intro hh
        obtain ⟨e,he,hc⟩ := hId hh
        exact ⟨e,he,fun k => (agree _ _ (l k) (hPart k).1 (r' k)).symm.trans (hc k)⟩

section Green

open P13.OneHole.ForestGreen

variable {M : Type*} [Monoid M] [Finite M]

/-- All strictly positive consecutive blocks have values in one
H-class. Its exact element count suffices for the height charge.
An arbitrary finite superset of that class also suffices. -/
theorem homogeneous_forest (w : ℕ→ℕ→M) (n : ℕ) (a : M) (P : Finset M) (hn : 0<n)
    (hMul : ∀ i j k,i<j → j<k → k≤n → w i k=w i j*w j k)
    (hH : ∀ i j,i<j → j≤n → SameH (w i j) a)
    (hP : ∀ z,SameH z a → z∈P) :
    OrderedTree w (3*P.card) 0 n := by
  classical
  by_cases hOne : n=1
  · exact OrderedTree.leaf _ hOne
  have h2 : 2≤n := by omega
  have h₁ := hH 0 1 (by decide) (by omega)
  have h₂ := hH 1 2 (by decide) h2
  have h12 := hH 0 2 (by decide) h2
  rw [hMul 0 1 2 (by decide) (by decide) h2] at h12
  obtain ⟨e,hId,he⟩ := sameH_has_idempotent (sameH_trans h₁ (sameH_symm h₂))
    (sameH_trans h12 (sameH_symm h₁))
  have hE := sameH_trans he h₁
  have hCE (i j : ℕ) (hij : i<j) (hj : j≤n) : SameH (w i j) e :=
    sameH_trans (hH _ _ hij hj) (sameH_symm hE)
  let label (i : ℕ) := if (i = 0 ∨ n < i) then e else w 0 i
  let W (i j : ℕ) := if j≤n then w i j else e
  have hC (i j : ℕ) (hi : i<j) (hh : label i=label j) : W i j=e := by
    by_cases hj : j≤n
    · have hj' : ¬(j = 0 ∨ n < j) := by omega
      simp only [W,if_pos hj]
      by_cases h0 : i=0
      · subst i
        simpa [label,hj'] using hh.symm
      · have hi' : ¬(i = 0 ∨ n < i) := by omega
        simp only [label,hj',hi',if_false] at hh
        have ht := hMul 0 i j (by omega) hi hj
        have hee : SameH e e := ⟨⟨⟨1,(mul_one _).symm⟩,⟨1,(mul_one _).symm⟩⟩,
          ⟨⟨1,(one_mul _).symm⟩,⟨1,(one_mul _).symm⟩⟩⟩
        apply sameH_cancel_left hId (hCE 0 i (by omega) (by omega)) (hCE i j hi hj) hee
        rw [←ht,←hh,(sameH_idem_actions hId (hCE 0 i (by omega) (by omega))).2]
    · simp [W,hj]
  have hPalette (i : ℕ) (hi : 0 < i) (hj : i < n) : label i∈P := by
    have hPos : ¬(i = 0 ∨ n < i) := by omega
    simp only [label,hPos,if_false]
    exact hP _ (hH _ _ hi hj.le)
  have H := forest_of_palette W label (fun _ => e) (fun _ => hId) hC P hn hPalette
  exact congr_inside H (fun _ r _ _ hr => by simp only [W,if_pos hr])

end Green

end P13.OneHole.ForestCut
