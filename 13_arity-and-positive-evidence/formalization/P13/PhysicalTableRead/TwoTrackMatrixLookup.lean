import P13.PhysicalTableRead.TwoTrackWideLookup

/-! Instantiating the bank lookup on a row-major bit matrix: useful
for adjacency or transition tables whose addresses are computed by
the caller. The input tape itself is just the flattened bit string. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker value)

def flatMatrix {R K : ℕ} (m : Fin R → Fin K → Bool) (p : Fin (R*K)) : Bool :=
  let ij := (finProdFinEquiv (m:=R) (n:=K)).symm p
  m ij.1 ij.2

def matrixAddress {R K : ℕ} (i : Fin R) (j : Fin K) : ℕ :=
  (finProdFinEquiv (i,j)).val+1

theorem matrixAddress_value {R K : ℕ} (i : Fin R) (j : Fin K) :
    matrixAddress i j=1+K*i.val+j.val := by
  unfold matrixAddress
  change j.val+K*i.val+1=_
  omega

def matrixPosition {R K : ℕ} (i : Fin R) (j : Fin K) : Fin (R*K+2) :=
  ⟨matrixAddress i j,by
    have h := (finProdFinEquiv (i,j)).isLt
    unfold matrixAddress
    omega⟩

theorem read_matrix_bit {R K : ℕ} (m : Fin R → Fin K → Bool) (i : Fin R) (j : Fin K) :
    readInput (flatMatrix m) (matrixPosition i j)=.bit (m i j) := by
  have h := (finProdFinEquiv (i,j)).isLt
  have h₀ : (matrixPosition i j).val≠0 := by
    change (finProdFinEquiv (i,j)).val+1≠0
    omega
  have h₁ : (matrixPosition i j).val≤R*K := by
    change (finProdFinEquiv (i,j)).val+1≤R*K
    omega
  have he : (⟨(matrixPosition i j).val-1,by omega⟩ : Fin (R*K))=finProdFinEquiv (i,j) := by
    apply Fin.ext
    change (finProdFinEquiv (i,j)).val+1-1=(finProdFinEquiv (i,j)).val
    omega
  simp [readInput,h₀,h₁,he,flatMatrix]

set_option maxHeartbeats 1000000 in
theorem matrix_lookup_result {C R K : ℕ} (m : Fin R → Fin K → Bool) (i : Fin R) (j : Fin K)
    (b : ℕ) (t : ℕ → Symbol) :
    lookupResult (C:=C) (flatMatrix m) (matrixAddress i j) b t =
      mapConfig rightPC (mapConfig rightPC
        (mapConfig rightPC (observed (C:=C) (.bit (m i j)) (matrixPosition i j) b t))) := by
  have h : (0 : Fin (R*K+2)).val+matrixAddress i j<R*K+2 := by
    simpa only [Fin.val_zero,Nat.zero_add] using (matrixPosition i j).isLt
  have ho : result (C:=C) (flatMatrix m) 0 (matrixAddress i j) b t=
      observed (C:=C) (.bit (m i j)) (matrixPosition i j) b t := by
    rw [result,dif_pos h]
    have he : (⟨(0 : Fin (R*K+2)).val+matrixAddress i j,h⟩ : Fin (R*K+2))=matrixPosition i j := by
      apply Fin.ext
      simp [matrixPosition]
    dsimp only
    rw [he,read_matrix_bit]
  simp only [lookupResult,ho]

/-- The actual physical program reads one cell in a row-major matrix,
assuming the bank already holds the specified matrix address.
No live column other than the designated scratch is overwritten. -/
theorem compiled_matrix_lookup {C R K : ℕ} (zero addr scratch : Fin C)
    (hzs : zero≠scratch) (m : Fin R → Fin K → Bool) (row : Fin R) (col : Fin K)
    (i : Fin (R*K+2)) (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0) (ha : value (column addr ws)=matrixAddress row col)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker) :
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (ws' : List (Row C)),
      as.length≤4*(4*(C*ws.length)+i.val+7+(matrixAddress row col+1)*(4*(C*ws.length)+3)) ∧
      Within (compile (lookup zero addr scratch)) (flatMatrix m) (2*(b+1+C*ws.length)+1)
        (encode (lookupStart addr i (b+1) t)) as ∧
      read (unboundedStep (compile (lookup zero addr scratch)) (flatMatrix m))
        (encode (lookupStart addr i (b+1) t)) as=
          encode (mapConfig rightPC (mapConfig rightPC
            (mapConfig rightPC (observed (C:=C) (.bit (m row col)) (matrixPosition row col) b u)))) ∧
      Rows u (b+1) ws' ∧ ws'.length=ws.length ∧ (∀ p, p≠scratch → column p ws'=column p ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=t p) := by
  obtain ⟨as,u,ws',hf,hs,hr,hu,hlen,hc,ho⟩ :=
    compiled_lookup zero addr scratch hzs (flatMatrix m) i b t ws hz hl hw hm
  rw [ha] at hf hr
  rw [matrix_lookup_result] at hr
  exact ⟨as,u,ws',hf,hs,hr,hu,hlen,hc,ho⟩

end P11.Complexity.WorkTape.TwoTrack.Wide
