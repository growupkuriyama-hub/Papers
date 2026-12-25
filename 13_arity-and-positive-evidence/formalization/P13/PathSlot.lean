import P13.PathPower
import P13.SlotLength

/-! The closing estimate of Section 6 of the edition of 25 December 2026
(evening) for one slot: Lemma "Decomposition of a slot" with the new
bound on the exponents. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod P13.Observation P13.Transient

variable {A S : Type*} [Semigroup S] [Fintype S]

/-- The length of one slot, with the exponents bounded by the path count. -/
theorem path_slot_length (I : MinimalIdeal S) (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (hF : FibreCondition I s) :
    ∃ C : ℕ, ∀ {Q : Type*} [Fintype Q] {J : BinaryCFG Q A} {Y : Q} {τ h l r : ℕ}
      (p : Parse J Y), Y∈J.initial → SubOne J.lang s → ShortChoice J τ → 0<τ → p.height≤h →
      l<r → r≤p.yield.length →
      (∀ d : ParseChange p l r, extendTyping s (FreeMonoid.ofList d.factor)=
        extendTyping s (FreeMonoid.ofList (ParseChange.unchanged p l r).factor) → r-l≤d.factor.length) →
      SlotMinimum s J.lang (FreeMonoid.ofList (ParseChange.unchanged p l r).factor) →
      let Λ := (2*h+1)*τ
      r-l≤C*(1+Λ+h*(Fintype.card Q)^2*Λ^3) := by
  classical
  obtain ⟨B,D,K,hDec⟩ := shortest_slot_decomposition I s onto hF
  let c₁ := B.sup FreeMonoid.length
  let c₂ := B.sup fun a => pathPowerConstant S a.length
  refine ⟨K*(D+1+c₁*c₂),?_⟩
  intro Q _ J Y τ h l r p hY hSub short hτ hh hlr hr hCut hMin Λ
  let V := h*(Fintype.card Q)^2*Λ^3
  let w := FreeMonoid.ofList (ParseChange.unchanged p l r).factor
  obtain ⟨ps,hK,hSpell,hParts⟩ := hDec p short hlr hr hCut
  have hSource : FreeMonoid.ofList p.yield=
      FreeMonoid.ofList (p.yield.take l)*w*FreeMonoid.ofList (p.yield.drop r) := by
    rw [←FreeMonoid.ofList_append,←FreeMonoid.ofList_append]
    exact congrArg FreeMonoid.ofList ((ParseChange.unchanged p l r).result_split hlr.le)
  have hFr {f : ℕ} (hf : f≤max ((2*p.height+1)*τ+1) D) : f≤(D+1)*(1+Λ) := by
    have h1 : (2*p.height+1)*τ≤Λ := Nat.mul_le_mul_right _ (by omega)
    have h2 : D≤D*(1+Λ) := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.add_mul,Nat.one_mul]
    exact hf.trans (max_le (by omega) (by omega))
  have hOne (x : SlotPart A) (hx : x∈ps) : x.word.length≤(D+1)*(1+Λ)+c₁*c₂*V := by
    have hX := hParts x hx
    rw [SlotPart.length_word]
    cases x with
    | small y => exact Nat.add_le_add (hFr hX.1) (Nat.zero_le _)
    | periodic u a k v =>
      obtain ⟨hfr,ha,_,hidem,_⟩ := hX
      apply Nat.add_le_add (hFr hfr)
      obtain ⟨x,y,hxy⟩ := slot_part_realizes hx
      rw [hSpell] at hxy
      have hxy' : w=(x*u)*a.val^k*(v*y) := by
        change w=_ at hxy
        rw [hxy]
        simp only [SlotPart.word,mul_assoc]
      have hMin' : SlotMinimum s J.lang ((x*u)*a.val^k*(v*y)) := by
        rw [←hxy']
        exact hMin
      have hSlot := SlotMinimum.factor hMin'
      have hWord : p.yield=(FreeMonoid.ofList (p.yield.take l)*(x*u)).toList++
          powerWord a.val.toList k++((v*y)*FreeMonoid.ofList (p.yield.drop r)).toList := by
        have h1 : FreeMonoid.ofList p.yield=(FreeMonoid.ofList (p.yield.take l)*(x*u))*a.val^k*
            ((v*y)*FreeMonoid.ofList (p.yield.drop r)) := by
          rw [hSource,hxy']
          simp only [mul_assoc]
        have h2 := congrArg FreeMonoid.toList h1
        rw [FreeMonoid.toList_mul,FreeMonoid.toList_mul] at h2
        have h3 : (a.val^k).toList=powerWord a.val.toList k := by
          have h4 := powerWord_ofList a.val.toList k
          rw [FreeMonoid.ofList_toList] at h4
          exact (congrArg FreeMonoid.toList h4).symm
        rw [h3] at h2
        exact h2
      have hk := path_power_bound I hY s hF hSub a hidem hSlot _ _ hWord short hτ hh
      have hc₂ : pathPowerConstant S a.val.length≤c₂ :=
        Finset.le_sup (f:=fun a : Word A => pathPowerConstant S a.length) ha
      have hc₁ : a.val.length≤c₁ := Finset.le_sup (f:=FreeMonoid.length) ha
      calc
        k*a.val.length ≤ (c₂*V)*c₁ := Nat.mul_le_mul (hk.trans (Nat.mul_le_mul_right _ hc₂)) hc₁
        _ = c₁*c₂*V := by ring
  have hTotal := SlotPart.fringe_sum hOne
  rw [hSpell] at hTotal
  have hLen : w.length=r-l := ParseChange.unchanged_len p hr
  rw [←hLen]
  refine hTotal.trans ((Nat.mul_le_mul_right _ hK).trans ?_)
  rw [Nat.mul_assoc K]
  apply Nat.mul_le_mul_left
  change _≤(D+1+c₁*c₂)*(1+Λ+V)
  have he : (D+1+c₁*c₂)*(1+Λ+V)=(D+1)*(1+Λ)+c₁*c₂*V+((D+1)*V+c₁*c₂*(1+Λ)) := by ring
  rw [he]
  exact Nat.le_add_right _ _

end P13.OneHole
