import P13.GuardedExchange
import P13.OneHolePowers
import P13.CrossingFamily

/-! Once the active triples share their two outer sites, their middle
sites form a crossing family. This module proves the entire
crossing stage of Lemma 5.4 independently of the incidence count. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG

variable {A N S : Type*} {G : BinaryCFG N A} [Semigroup S] {m : ℕ}

theorem middle_sites_bound_of_excluded [Fintype N] (a z : PosWord A)
    (pre post : Word A) (x y : Fin m → Word A) (δ : Fin m → ℕ) (D Λ₀ E : ℕ)
    (hPos : ∀ i, 0<δ i ∧ δ i<D) (hInj : Function.Injective δ)
    (hx : ∀ i, ∃ w, x i=z.val*w) (hy : ∀ i, ∃ w, y i=z.val*w)
    (ex : ∀ i, WordDist G.lang (x i*z.val) (a.val^δ i*z.val))
    (ey : ∀ i, WordDist G.lang (y i*z.val) (a.val^(D-δ i)*z.val))
    (hLenX : ∀ i, (x i).length≤Λ₀) (hLenY : ∀ i, (y i).length≤Λ₀)
    (hLenZ : z.val.length≤Λ₀) (hLenE : pre.length+post.length≤E)
    (hNo : ∀ k, 0<k → k≤3*D → k≠2*D → pre*a.val^k*z.val*post∉G.lang)
    (hGood : pre*a.val^(2*D)*z.val*post∈G.lang) :
    m≤3*Fintype.card N*(5*Λ₀+E+1)^2 := by
  let u (i : Fin m) := (x i).toList
  let v (i : Fin m) := (y i).toList
  let tail := z.val.toList++post.toList
  let power (i j k l : Fin m) := δ i+δ j+(D-δ k)+(D-δ l)
  have hWord (i j k l : Fin m) :
      FreeMonoid.ofList (pre.toList++u i++u j++v k++v l++tail) ∈ G.lang ↔
        pre*a.val^(power i j k l)*z.val*post∈G.lang := by
    have h := guarded_four (hx i) (hx j) (hy k) (hy l) (ex i) (ex j) (ey k) (ey l) pre post
    simpa only [u,v,tail,power,FreeMonoid.ofList_append,FreeMonoid.ofList_toList,mul_assoc] using h
  have hEvery (i j : Fin m) : power i j i j=2*D := by
    have h₁ := hPos i
    have h₂ := hPos j
    dsimp only [power]
    omega
  have hPosX (i : Fin m) : u i≠[] := by
    obtain ⟨r,hr⟩ := hx i
    intro h0
    have he : x i=1 := by simpa [u] using congrArg FreeMonoid.ofList h0
    have hn := (FreeMonoid.length_eq_zero.not.mpr z.property)
    have hh := congrArg FreeMonoid.length (hr.symm.trans he)
    simp only [FreeMonoid.length_mul,FreeMonoid.length_one] at hh
    omega
  have hPosY (i : Fin m) : v i≠[] := by
    obtain ⟨r,hr⟩ := hy i
    intro h0
    have he : y i=1 := by simpa [v] using congrArg FreeMonoid.ofList h0
    have hn := (FreeMonoid.length_eq_zero.not.mpr z.property)
    have hh := congrArg FreeMonoid.length (hr.symm.trans he)
    simp only [FreeMonoid.length_mul,FreeMonoid.length_one] at hh
    omega
  apply Crossing.crossing_bound (G:=G) (Λ:=5*Λ₀+E) pre.toList tail u v hPosX hPosY
  · intro i j
    exact (hWord i j i j).mpr (by rw [hEvery]; exact hGood)
  · intro i j
    have h1 := hLenX i
    have h2 := hLenX j
    have h3 := hLenY i
    have h4 := hLenY j
    simp only [Crossing.crossed,u,v,tail,List.length_append]
    simp only [FreeMonoid.length] at h1 h2 h3 h4 hLenZ hLenE
    omega
  · intro i j i' hi hG
    have hi' := Ne.symm (fun h => hi (hInj h))
    have hd₁ := hPos i
    have hd₂ := hPos j
    have hd₃ := hPos i'
    exact hNo (power i' j i j) (by unfold power; omega)
      (by unfold power; omega) (by unfold power; omega) ((hWord i' j i j).mp hG)
  · intro i j j' hj hG
    have hj' := Ne.symm (fun h => hj (hInj h))
    have hd₁ := hPos i
    have hd₂ := hPos j
    have hd₃ := hPos j'
    exact hNo (power i j' i j) (by unfold power; omega)
      (by unfold power; omega) (by unfold power; omega) ((hWord i j' i j).mp hG)
  · intro i j i' hi hG
    have hi' := Ne.symm (fun h => hi (hInj h))
    have hd₁ := hPos i
    have hd₂ := hPos j
    have hd₃ := hPos i'
    exact hNo (power i j i' j) (by unfold power; omega)
      (by unfold power; omega) (by unfold power; omega) ((hWord i j i' j).mp hG)

theorem middle_sites_bound [Fintype N] (s : PosWord A →ₙ* S)
    (hSub : SubOne G.lang s) (a z : PosWord A) (idem : s a*s a=s a)
    (pre post : Word A) (x y : Fin m → Word A) (δ : Fin m → ℕ) (D Λ₀ E : ℕ)
    (hPos : ∀ i, 0<δ i ∧ δ i<D) (hInj : Function.Injective δ)
    (hx : ∀ i, ∃ w, x i=z.val*w) (hy : ∀ i, ∃ w, y i=z.val*w)
    (ex : ∀ i, WordDist G.lang (x i*z.val) (a.val^δ i*z.val))
    (ey : ∀ i, WordDist G.lang (y i*z.val) (a.val^(D-δ i)*z.val))
    (hLenX : ∀ i, (x i).length≤Λ₀) (hLenY : ∀ i, (y i).length≤Λ₀)
    (hLenZ : z.val.length≤Λ₀) (hLenE : pre.length+post.length≤E)
    (hPeriod : (3*D : ℕ)≤period G.lang a)
    (hGood : pre*a.val^(2*D)*z.val*post∈G.lang) :
    m≤3*Fintype.card N*(5*Λ₀+E+1)^2 := by
  have hNo (n : ℕ) (hn : 0<n) (hN : n≤3*D) (hne : n≠2*D) :
      pre*a.val^n*z.val*post∉G.lang := by
    intro hYes
    have hp : pre*a.val^(2*D)*(z.val*post)∈G.lang := by simpa only [mul_assoc] using hGood
    have hq : pre*a.val^n*(z.val*post)∈G.lang := by simpa only [mul_assoc] using hYes
    by_cases hlt : n<2*D
    · exact distinct_powers_of_le_period s a hSub idem hPeriod hn hlt (by omega) pre (z.val*post) ⟨hq,hp⟩
    · exact distinct_powers_of_le_period s a hSub idem hPeriod (by omega) (by omega : 2*D<n)
        hN pre (z.val*post) ⟨hp,hq⟩
  exact middle_sites_bound_of_excluded a z pre post x y δ D Λ₀ E hPos hInj hx hy ex ey
    hLenX hLenY hLenZ hLenE hNo hGood

end P13.OneHole
