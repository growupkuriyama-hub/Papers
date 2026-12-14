import P13.ForestRepeatedCuts

/-! A singleton cut class needs one joining node, instead of
charging three levels to a one-element group palette. -/
namespace P13.OneHole.ForestGreen

open P13.OneHole.ForestCut
variable {M : Type*} [Monoid M] [Fintype M]

theorem singleton_colour_middle (w : ℕ→ℕ→M) (n : ℕ) (a : M) (r H : ℕ) (hr : 0 < r)
    (hJ : ∀ i j,i < j → j ≤ n → SameJ (w i j) a)
    (hMul : ∀ i j k,i < j → j < k → k ≤ n → w i k=w i j*w j k)
    (c : Fin (r+1)→ℕ) (hc : StrictMono c)
    (hBound : ∀ k,0 < c k ∧ c k < n)
    (hSame : ∀ k,colour w (c k)=colour w (c 0))
    (hCard : (colour w (c 0)).card=1)
    (hAtom : ∀ k : Fin r, OrderedTree w H (c k.castSucc) (c k.succ)) :
    OrderedTree w (H+1) (c 0) (c (Fin.last r)) := by
  classical
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hCard
  have hVal (i j : Fin (r+1)) (hij : i<j) : w (c i) (c j)=e := by
    have hv := equal_colour_interval w n a hJ hMul (hBound i).1 (hc hij) (hBound j).2
      ((hSame i).trans (hSame j).symm)
    rwa [hSame i,he,Finset.mem_singleton] at hv
  by_cases hr' : r=1
  · let z : Fin r := ⟨0,hr⟩
    have hz : z.castSucc=0 := rfl
    have hLast : z.succ=Fin.last r := Fin.ext hr'.symm
    have h := (hAtom z).raise
    rwa [hz,hLast] at h
  · refine .inr ⟨r,c,by omega,rfl,rfl,fun k => ⟨hc (by change k.val<k.val+1; omega),hAtom k⟩,?_⟩
    intro hR
    let j : Fin (r+1) := ⟨1,by omega⟩
    let k : Fin (r+1) := ⟨2,by omega⟩
    have h1 : (0 : Fin (r+1))<j := by change 0 < 1; decide
    have h2 : j<k := by change 1 < 2; decide
    have hE := hMul _ _ _ (hc h1) (hc h2) (hBound k).2.le
    rw [hVal _ _ (h1.trans h2),hVal _ _ h1,hVal _ _ h2] at hE
    exact ⟨e,hE.symm,fun i => hVal _ _ (by change i.val < i.val+1; omega)⟩

end P13.OneHole.ForestGreen
