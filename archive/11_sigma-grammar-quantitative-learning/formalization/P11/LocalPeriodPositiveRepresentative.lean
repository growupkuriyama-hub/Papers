import P11.LocalPeriodFromLots

/-! Positive residues after an intrinsic period. In particular a
zero ordinary remainder is represented by the positive period,
not by an empty word. -/

namespace P11.FixedTyping.LocalPeriod

open BinaryCFG FreeMonoid

theorem periodic_add_mul {W : Type*} [Monoid W] {L : Set W} {a : W}
    {d : ℕ} (per : WordDist L a (a^(1+d))) (k j : ℕ) :
    WordDist L (a^(j+1)) (a^(j+1+d*k)) := by
  induction k with
  | zero => simp only [Nat.mul_zero,Nat.add_zero]; exact WordDist.refl _
  | succ k ih =>
    have h := per.append_left (a^(j+d*k))
    conv at h => lhs; rw [←pow_succ]
    rw [←pow_add] at h
    rw [show j+1+d*(k+1)=(j+d*k)+(1+d) by rw [Nat.mul_succ]; omega]
    exact ih.trans (by simpa only [show j+1+d*k=j+d*k+1 by omega] using h)

theorem residue_positive {W : Type*} [Monoid W] {L : Set W} {a : W}
    {d n : ℕ} (hd : 0<d) (hn : 0<n) (per : WordDist L a (a^(1+d))) :
    ∃ j, 0<j ∧ j≤d ∧ WordDist L (a^n) (a^j) := by
  let j := (n-1)%d
  let k := (n-1)/d
  have hJ : j<d := Nat.mod_lt _ hd
  have he := Nat.mod_add_div (n-1) d
  have hN : j+1+d*k=n := by dsimp only [j,k]; omega
  have h := (periodic_add_mul per k j).symm
  rw [hN] at h
  exact ⟨j+1,by omega,by omega,h⟩

/-- A bound on all period-free initial windows is already a bound
on a positive equivalent power, whether the original has no
intrinsic period or has one outside a short window. -/
theorem representative_of_window_bound {W M : Type*} [Monoid W] [Monoid M]
    {L : Set W} {a : W} (s : W →* M) (he : s a*s a=s a) {n C : ℕ} (hn : 0<n)
    (hWindow : ∀ R≤n, (∀ i, 0 < i → i < R → ¬WordDist L a (a^(1+i))) → R≤C) :
    ∃ j, 0<j ∧ j≤C ∧ s (a^j)=s a ∧ WordDist L (a^n) (a^j) := by
  have hp (j : ℕ) (hj : 0<j) : s (a^j)=s a := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [map_pow]
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,ih (Nat.succ_pos _),he]
  by_cases hnC : n≤C
  · exact ⟨n,hn,hnC,hp n hn,WordDist.refl _⟩
  have hex : ∃ d, 0<d ∧ d≤C ∧ WordDist L a (a^(1+d)) := by
    apply Classical.byContradiction
    intro h
    have hBound := hWindow (C+1) (by omega) (fun i hi hIC hDist =>
      h ⟨i,hi,by omega,hDist⟩)
    omega
  obtain ⟨d,hd,hC,hper⟩ := hex
  obtain ⟨j,hj,hDj,h⟩ := residue_positive hd hn hper
  exact ⟨j,hj,hDj.trans hC,hp j hj,h⟩

/-- The coefficient in the local bound is independent of grammar
size, derivation length, and ordinary thickness. -/
def localPowerConstant (alphabetBlock states cornerExponent minimumSize : ℕ) : ℕ :=
  let A₀ := states+1
  let F := 2*A₀+1
  let B := cornerExponent*states*(F+3)+2
  let f := 2*((F*B+1)*(A₀*alphabetBlock))
  let c := (2*B+2)*alphabetBlock
  let M := minimumSize^2
  let C₀ := 4*f*(3*M+2)
  let E₀ := 1+2*F+1
  let C₁ := c+M*(F+c)+2*f*alphabetBlock
  C₀*6*3^6+(162*C₀)*(16*(E₀+3*C₁+1)^2)^2*32^9

/-- A nonempty idempotent power in the shortest typed derivation
has a bounded positive replacement of the same type and distribution. -/
theorem local_power_representative
    {N A S : Type*} [Fintype N] [DecidableEq N] [Semigroup S] [Fintype S] [DecidableEq S]
    {G : BinaryCFG N A} {X Y : N} {p : Parse G X}
    {a pre post : List A} {copies T u : ℕ} (short : ShortChoice G T)
    (reach : ParseContext G X Y) (hInit : Y∈G.initial)
    (K : MinimalIdeal S) (s : PosWord A →ₙ* S) (hF : FibreCondition K s)
    (hOnto : Function.Surjective s) (hL : WordSubst G.lang (extendTyping s))
    (hBest : p.typedShortest (extendTyping s))
    {e : S} (hi : e*e=e) (hType : extendTyping s (ofList a)=(e : WithOne S))
    (hu : 0<u) (hU : letI := Corner.monoid e hi; ∀ x : Corner e, x^u*x^u=x^u)
    (ha : 0<a.length) (hT : 0<T)
    (hHeight : p.height≤Fintype.card N*(Fintype.card S+1))
    (hp : p.yield=pre++powerWord a copies++post) (hCopies : 0<copies) :
    let n := Fintype.card N
    let P := n^3*T
    let C := localPowerConstant a.length (Fintype.card S) u (Nat.card K.carrier)
    ∃ j, 0<j ∧ j≤C*P*(n*P^2)^2 ∧
      (extendTyping s) ((ofList a)^j)=(e : WithOne S) ∧
      WordDist G.lang ((ofList a)^copies) ((ofList a)^j) := by
  have he : (extendTyping s) (ofList a)*(extendTyping s) (ofList a)=(extendTyping s) (ofList a) := by
    rw [hType,←WithOne.coe_mul,hi]
  obtain ⟨j,hj,hjC,hjType,hjDist⟩ := representative_of_window_bound (extendTyping s) he hCopies
    (C:=(localPowerConstant a.length (Fintype.card S) u (Nat.card K.carrier)) *
      (Fintype.card N^3*T) * (Fintype.card N*(Fintype.card N^3*T)^2)^2)
    (fun R hR hSmall => local_period_bound_from_lots short reach hInit K s hF
      hOnto hL hBest hi hType hu hU ha hT hHeight hp hR hSmall)
  exact ⟨j,hj,hjC,hjType.trans hType,hjDist⟩

end P11.FixedTyping.LocalPeriod
