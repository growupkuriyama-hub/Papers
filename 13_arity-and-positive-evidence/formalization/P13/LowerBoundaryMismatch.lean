import P13.Arity
import P11.LowerMarkerSync

/-! Exact marker recognition from a whole base-block overlap.
Unlike the earlier phase-rigid proof, this uses the first mismatch
of the following guard and does not assume the base is primitive. -/
namespace P13.Lower
open P11.FixedTyping.LowerCodeWords P11.FixedTyping.LowerMarkerSync FreeMonoid

variable {A : Type*}

private theorem first_mismatch {a b : Word A} (he : a.length=b.length) (hne : a≠b) :
    ∃ k<a.length, a.toList[k]?≠b.toList[k]? ∧ ∀ j<k, a.toList[j]?=b.toList[j]? := by
  classical
  have hd : ∃ k : ℕ, a.toList[k]?≠b.toList[k]? := by
    by_contra! h
    exact hne (FreeMonoid.toList.injective (List.ext_getElem? h))
  let k := Nat.find hd
  have hk := Nat.find_spec hd
  have hL : k<a.length := by
    by_contra! h
    have hA : a.toList.length ≤ k := h
    have hB : b.toList.length ≤ k := by change b.length ≤ k; rwa [←he]
    exact hk ((List.getElem?_eq_none hA).trans (List.getElem?_eq_none hB).symm)
  exact ⟨k,hL,hk,fun j hj => by
    by_cases heq : a.toList[j]?=b.toList[j]?
    · exact heq
    · exact False.elim ((Nat.not_le_of_lt hj) (Nat.find_min' hd heq))⟩

theorem marker_starts_agree_of_overlap {read : ℕ → Option A}
    {a b : Word A} (he : a.length=b.length) (hne : a≠b)
    {r p q t : ℕ}
    (hp : RepeatsAt read a p (r*a.length)) (hq : RepeatsAt read a q (r*a.length))
    (bp : BlockAt read b (p+r*a.length)) (bq : BlockAt read b (q+r*a.length))
    (hP : p ≤ t) (hQ : q ≤ t) (hPT : t+a.length ≤ p+r*a.length) (hQT : t+a.length ≤ q+r*a.length) :
    p=q := by
  obtain ⟨k,hk,hdiff,hBefore⟩ := first_mismatch he hne
  let D := r*a.length
  have hd : 0<a.length := hk.pos
  let expected (u i : ℕ) := a.toList[(i-u)%a.length]?
  have phase (i : ℕ) (hi : t ≤ i) : expected p i=expected q i := by
    let z := (i-t)%a.length
    have hz : z<a.length := Nat.mod_lt _ hd
    have htz : t+z ≤ i := by have := Nat.mod_le (i-t) a.length; omega
    have hx := hp (t+z-p) (by omega)
    have hy := hq (t+z-q) (by omega)
    rw [Nat.add_sub_of_le (hP.trans (Nat.le_add_right _ _))] at hx
    rw [Nat.add_sub_of_le (hQ.trans (Nat.le_add_right _ _))] at hy
    have hMod (u : ℕ) (hu : u ≤ t) : (i-u)%a.length=(t+z-u)%a.length := by
      have h1 : i-u=(t-u)+(i-t) := by omega
      have h2 : t+z-u=(t-u)+z := by omega
      rw [h1,h2,Nat.add_mod (t-u) (i-t),Nat.add_mod (t-u) z]
      simp only [z,Nat.mod_mod]
    change a.toList[(i-p)%a.length]?=a.toList[(i-q)%a.length]?
    rw [hMod p hP,hMod q hQ]
    exact hx.symm.trans hy
  have defect (u : ℕ) (bu : BlockAt read b (u+D)) :
      read (u+D+k)≠expected u (u+D+k) := by
    have hr := bu k (he ▸ hk)
    dsimp only [expected]
    have hM : (u+D+k-u)%a.length=k := by
      have heq : u+D+k-u=D+k := by omega
      rw [heq]
      dsimp only [D]
      rw [Nat.mul_comm r a.length,Nat.mul_add_mod,Nat.mod_eq_of_lt hk]
    rw [hM,hr]
    exact Ne.symm hdiff
  have before (u i : ℕ) (hu : u ≤ i) (hi : i<u+D+k)
      (ru : RepeatsAt read a u D) (bu : BlockAt read b (u+D)) :
      read i=expected u i := by
    by_cases hIn : i<u+D
    · have h := ru (i-u) (by omega)
      rwa [Nat.add_sub_of_le hu] at h
    · let j := i-(u+D)
      have hj : j<k := by omega
      have h := bu j (he ▸ (hj.trans hk))
      have eq : u+D+j=i := Nat.add_sub_of_le (Nat.le_of_not_gt hIn)
      have hM : (i-u)%a.length=j := by
        rw [←eq]
        have hh : u+D+j-u=D+j := by omega
        rw [hh]
        dsimp only [D]
        rw [Nat.mul_comm r a.length,Nat.mul_add_mod,Nat.mod_eq_of_lt (hj.trans hk)]
      rw [eq,←hBefore j hj] at h
      simpa only [expected,hM] using h
  apply Classical.byContradiction
  intro hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hh := before q (p+D+k) (by omega) (by omega) hq bq
    exact defect p bp (hh.trans (phase _ (by omega)).symm)
  · have hh := before p (q+D+k) (by omega) (by omega) hp bp
    exact defect q bq (hh.trans (phase _ (by omega)))

end P13.Lower
