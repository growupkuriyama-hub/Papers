import P11.LowerCodePositions

/-! The designated-marker synchronization argument. The reader is
an optional letter lookup by absolute offset. The hypotheses say
exactly which marker and guard substrings the codewords supply,
separately from this uniqueness proof. -/

namespace P11.FixedTyping.LowerMarkerSync

open FreeMonoid LowerCodeWords LowerCodePositions

variable {A : Type*}

def RepeatsAt (read : ℕ → Option A) (a : FreeMonoid A) (p len : ℕ) : Prop :=
  ∀ j < len, read (p+j) = a.toList[j%a.length]?

def BlockAt (read : ℕ → Option A) (b : FreeMonoid A) (p : ℕ) : Prop :=
  ∀ j < b.length, read (p+j) = b.toList[j]?

private theorem phase_at_overlap {read : ℕ → Option A} {a : FreeMonoid A}
    (ha : Primitive a) (hd : 0 < a.length) {p q D b : ℕ}
    (hp : RepeatsAt read a p D) (hq : RepeatsAt read a q D)
    (hpb : p ≤ b) (hqb : q ≤ b) (hpD : b+a.length ≤ p+D) (hqD : b+a.length ≤ q+D) :
    p ≡ q [MOD a.length] := by
  have phase : b-p ≡ b-q [MOD a.length] := phase_rigid ha hd (by
    intro j hj
    have hx := hp (b-p+j) (by omega)
    have hy := hq (b-q+j) (by omega)
    rw [show p+(b-p+j)=b+j by omega] at hx
    rw [show q+(b-q+j)=b+j by omega] at hy
    exact hx.symm.trans hy)
  apply Nat.ModEq.add_left_cancel' (b-p)
  calc
    b-p+p = b-q+q := by omega
    _ ≡ b-p+q [MOD a.length] := phase.symm.add_right q

private theorem aligned_displacement {d p q : ℕ} (h : p ≤ q)
    (hm : q ≡ p [MOD d]) : (q-p)%d = 0 := by
  have hh : p+(q-p) ≡ p+0 [MOD d] := by
    rw [Nat.add_sub_of_le h, Nat.add_zero]
    exact hm
  have hc := Nat.ModEq.add_left_cancel' p hh
  simpa [Nat.ModEq] using hc

private theorem different_guard {read : ℕ → Option A} {a b : FreeMonoid A}
    (hl : a.length = b.length) (hne : a ≠ b) {p D q : ℕ}
    (hp : RepeatsAt read a p D) (h₁ : p ≤ q) (h₂ : q+a.length ≤ p+D)
    (hmod : p ≡ q [MOD a.length]) (hb : BlockAt read b q) : False := by
  apply hne
  apply FreeMonoid.toList.injective
  apply List.ext_getElem?
  intro j
  by_cases hj : j < a.length
  · have hz := aligned_displacement h₁ hmod.symm
    have he := hp (q-p+j) (by omega)
    rw [show p+(q-p+j)=q+j by omega, Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hj] at he
    exact he.symm.trans (hb j (hl ▸ hj))
  · have haj : a.toList.length ≤ j := Nat.le_of_not_gt hj
    have hbj : b.toList.length ≤ j := by
      change b.length ≤ j
      exact hl ▸ Nat.le_of_not_gt hj
    rw [List.getElem?_eq_none haj, List.getElem?_eq_none hbj]

theorem marker_start_unique {read : ℕ → Option A} {a b : FreeMonoid A}
    (ha : Primitive a) (hd : 0 < a.length) (hl : a.length = b.length) (hne : a ≠ b)
    {k r n p : ℕ} (hwidth : a.length+r*a.length ≤ k)
    (hgap : k+2*a.length ≤ 2*(r*a.length))
    (hp : p+r*a.length ≤ n*k)
    (hdesign : ∀ j < n,
      BlockAt read b (j*k) ∧ RepeatsAt read a (j*k+a.length) (r*a.length) ∧
      BlockAt read b (j*k+a.length+r*a.length))
    (hrep : RepeatsAt read a p (r*a.length)) :
    ∃ j < n, p = j*k+a.length := by
  obtain ⟨j,hj,cut,hp₁,hp₂,hj₁,hj₂⟩ := full_block_overlap hd hwidth hgap hp
  obtain ⟨hleft, hmarked, hright⟩ := hdesign j hj
  have hm := phase_at_overlap ha hd hrep hmarked hp₁ hj₁ hp₂ hj₂
  have hlphase : p ≡ j*k [MOD a.length] := hm.trans (by
    show (j*k+a.length)%a.length = (j*k)%a.length
    rw [Nat.add_mod_right])
  by_cases he : p = j*k+a.length
  · exact ⟨j,hj,he⟩
  have hbase : j*k ≡ j*k+a.length+r*a.length [MOD a.length] := by
    show (j*k)%a.length = (j*k+a.length+r*a.length)%a.length
    rw [Nat.add_mod (j*k+a.length), Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod, Nat.add_mod_right]
  rcases lt_or_gt_of_ne he with hlt | hgt
  · have hb : p ≤ j*k := by
      by_contra bad
      have hgt' : j*k < p := lt_of_not_ge bad
      have hdif : p-j*k < a.length := by omega
      have hz := aligned_displacement hgt'.le hlphase
      rw [Nat.mod_eq_of_lt hdif] at hz
      omega
    exact False.elim (different_guard hl hne hrep hb (by omega) hlphase hleft)
  · have hb : j*k+2*a.length ≤ p := by
      by_contra bad
      have hlt' : p < j*k+2*a.length := lt_of_not_ge bad
      have hdif : p-(j*k+a.length) < a.length := by omega
      have hz := aligned_displacement hgt.le hm
      rw [Nat.mod_eq_of_lt hdif] at hz
      omega
    exact False.elim (different_guard hl hne hrep (by omega) (by omega)
      (hlphase.trans hbase) hright)

theorem same_marked_offset {k d a b t j l : ℕ}
    (ha : a+t = j*k+d) (hb : b+t = l*k+d) : a%k = b%k := by
  apply Nat.ModEq.add_right_cancel' t
  rw [ha,hb]
  simp [Nat.ModEq, Nat.mul_add_mod, Nat.mul_comm j k, Nat.mul_comm l k]

theorem covers_marker_between_tokens {k d D o p q j : ℕ}
    (ho : o < k) (hM : d+D ≤ o)
    (hp : p ≤ j*k+o) (hq : (j+1)*k+o < q) :
    p ≤ (j+1)*k+d ∧ (j+1)*k+d+D ≤ q := by
  rw [Nat.add_mul, Nat.one_mul] at hq ⊢
  omega

end P11.FixedTyping.LowerMarkerSync
