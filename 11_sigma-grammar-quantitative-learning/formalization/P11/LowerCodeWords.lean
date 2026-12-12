import P11.GuardedBlocks
import Mathlib.Data.List.Rotate
import P11.LowerSourceParser

/-! The physical code of the fixed-alphabet lower bound: properties
of the two long blocks, the two-sided tags, the uniform lengths, and
the monoid values. Positional synchronization is separate. -/

namespace P11.FixedTyping.LowerCodeWords
open FreeMonoid LowerSourceParser

variable {A : Type*}

/-- Monoid words are measured in literal terminal letters. -/
theorem len_pow (w : FreeMonoid A) (n : ℕ) : (w^n).length = w.length*n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, length_mul, ih, Nat.mul_succ]

private theorem prefix_mul (u v : FreeMonoid A) : u.toList <+: (u*v).toList :=
  ⟨v.toList, rfl⟩

private theorem prefix_of_prefix_length {u v w : FreeMonoid A}
    (hu : u.toList <+: w.toList) (hv : v.toList <+: w.toList)
    (h : u.length ≤ v.length) : u.toList <+: v.toList := by
  rcases List.prefix_or_prefix_of_prefix hu hv with h' | h'
  · exact h'
  · have he : v.toList = u.toList :=
      h'.eq_of_length (Nat.le_antisymm h'.length_le h)
    rw [he]

private theorem same_length_prefix {u v w : FreeMonoid A}
    (hu : u.toList <+: w.toList) (hv : v.toList <+: w.toList)
    (h : u.length = v.length) : u = v :=
  FreeMonoid.toList.injective ((prefix_of_prefix_length hu hv h.le).eq_of_length h)

private theorem prefix_prepend {u v : FreeMonoid A}
    (h : u.toList <+: v.toList) (x : FreeMonoid A) : (x*u).toList <+: (x*v).toList := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z, by simp only [toList_mul, List.append_assoc, hz]⟩

theorem commute_of_long_overlap {u v r : FreeMonoid A} {ell m : ℕ}
    (hlim : u.length+r.length ≤ u.length*ell) (hell : 0 < ell) (hm : 0 < m)
    (he : u^ell*v = r^m) : Commute u v := by
  obtain ⟨ell, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hell.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hp := prefix_mul (u^(ell+1)) v
  have hu : u.toList <+: (u^(ell+1)*v).toList :=
    List.IsPrefix.trans (by rw [pow_succ']; exact prefix_mul _ _) hp
  have hr : r.toList <+: (u^(ell+1)*v).toList := by
    rw [he, pow_succ']
    exact prefix_mul r _
  have hl : r.length ≤ (u^ell).length := by
    rw [Nat.mul_succ] at hlim
    rw [len_pow]
    omega
  have hr' : r.toList <+: (u^ell).toList := by
    have h' : (u^ell).toList <+: (u^(ell+1)*v).toList :=
      List.IsPrefix.trans (by rw [pow_succ]; exact prefix_mul _ _) hp
    exact prefix_of_prefix_length hr h' hl
  have hlen := congrArg FreeMonoid.length he
  simp only [length_mul, len_pow, Nat.mul_succ] at hlen
  have hlen' : u.length ≤ (r^m).length := by
    rw [len_pow]
    have h' : u.length*ell + u.length ≥ u.length + r.length := by
      simpa only [Nat.mul_succ] using hlim
    omega
  have hu' : u.toList <+: (r^m).toList := by
    have hp' : (r^m).toList <+: (u^(ell+1)*v).toList := by
      rw [he, pow_succ]
      exact prefix_mul _ _
    exact prefix_of_prefix_length hu hp' hlen'
  have hp₁ : (u*r).toList <+: (u^(ell+1)*v).toList := by
    have h := prefix_prepend hr' u
    rw [← pow_succ'] at h
    exact h.trans hp
  have hp₂ : (r*u).toList <+: (u^(ell+1)*v).toList := by
    rw [he, pow_succ']
    exact prefix_prepend hu' r
  have hc : Commute u r := same_length_prefix hp₁ hp₂ (by simp [length_mul, Nat.add_comm])
  have h := (hc.pow_right (m+1)).eq
  rw [← he] at h
  have hh : u^(ell+1)*(u*v) = u^(ell+1)*(v*u) := calc
    _ = u*(u^(ell+1)*v) := by rw [← mul_assoc, ← pow_succ, pow_succ' u (ell+1), mul_assoc]
    _ = (u^(ell+1)*v)*u := h
    _ = _ := mul_assoc _ _ _
  exact mul_left_cancel hh

/-- This primitive-block proof only uses literal prefixes and
cancellation: no separate finite-word period theorem is assumed. -/
theorem no_proper_power {u v r : FreeMonoid A} {ell m : ℕ}
    (hu : u ≠ 1) (huv : ¬ Commute u v)
    (hell : v.length+2*u.length ≤ ell*u.length) (hm : 2 ≤ m) :
    u^ell*v ≠ r^m := by
  intro he
  have hp : 0 < u.length := Nat.pos_of_ne_zero (fun h => hu (length_eq_zero.mp h))
  have hpos : 0 < ell := by
    by_contra! h
    have : ell = 0 := by omega
    rw [this, Nat.zero_mul] at hell
    omega
  have hlen := congrArg FreeMonoid.length he
  simp only [length_mul, len_pow] at hlen
  have hr := Nat.mul_le_mul_left r.length hm
  rw [Nat.mul_comm ell u.length] at hell
  exact huv (commute_of_long_overlap (by omega) hpos (by omega) he)

def marker (a b : FreeMonoid A) (r : ℕ) : FreeMonoid A := b*a^r*b

def tag (a b : FreeMonoid A) : Letter → FreeMonoid A
  | .leaf => a*a
  | .full => a*b
  | .reduced => b*a

def payload (a xi : FreeMonoid A) : Letter → FreeMonoid A
  | .leaf | .full => a^xi.length
  | .reduced => xi^a.length

def code (a b xi : FreeMonoid A) (x : Letter) : FreeMonoid A :=
  marker a b (xi.length+8) * tag a b x * payload a xi x * tag a b x

def width (a xi : FreeMonoid A) : ℕ := (xi.length+8+6+xi.length)*a.length

def offset (a xi : FreeMonoid A) : ℕ := (xi.length+8+4)*a.length

theorem tag_length {a b : FreeMonoid A} (h : a.length = b.length) (x : Letter) :
    (tag a b x).length = 2*a.length := by
  cases x <;> simp only [tag, length_mul, ← h] <;> omega

theorem payload_length (a xi : FreeMonoid A) (x : Letter) :
    (payload a xi x).length = xi.length*a.length := by
  cases x <;> simp [payload, len_pow, Nat.mul_comm]

theorem marker_length {a b : FreeMonoid A} (h : a.length = b.length) (r : ℕ) :
    (marker a b r).length = (r+2)*a.length := by
  simp only [marker, length_mul, len_pow, ← h, Nat.add_mul]
  rw [Nat.mul_comm a.length r]
  omega

theorem code_length {a b xi : FreeMonoid A} (h : a.length = b.length) (x : Letter) :
    (code a b xi x).length = width a xi := by
  simp only [code, width, length_mul, tag_length h, marker_length h, payload_length,
    Nat.add_mul, Nat.mul_succ]
  omega

theorem tag_injective {a b : FreeMonoid A} (h : a.length = b.length) (hne : a ≠ b) :
    Function.Injective (tag a b) := by
  have first_eq {u v p q : FreeMonoid A} (hl : u.length = v.length)
      (he : u*p = v*q) : u = v :=
    same_length_prefix (prefix_mul u p) (he.symm ▸ prefix_mul v q) hl
  intro x y he
  cases x <;> cases y <;> try rfl
  all_goals simp only [tag] at he
  · exact False.elim (hne (mul_left_cancel he))
  · exact False.elim (hne (first_eq h he))
  · exact False.elim (hne (mul_left_cancel he.symm))
  · exact False.elim (hne (first_eq h he))
  · exact False.elim (hne (first_eq h he.symm))
  · exact False.elim (hne (first_eq h he.symm))

theorem code_injective {a b xi : FreeMonoid A} (h : a.length = b.length) (hne : a ≠ b) :
    Function.Injective (code a b xi) := by
  intro x y he
  have hp₁ := prefix_mul (marker a b (xi.length+8)*tag a b x) (payload a xi x*tag a b x)
  have hp₂ := prefix_mul (marker a b (xi.length+8)*tag a b y) (payload a xi y*tag a b y)
  have hx : (marker a b (xi.length+8)*tag a b x).toList <+: (code a b xi x).toList :=
    by simpa only [code, mul_assoc] using hp₁
  have hy : (marker a b (xi.length+8)*tag a b y).toList <+: (code a b xi x).toList := by
    rw [he]
    simpa only [code, mul_assoc] using hp₂
  have hl : (marker a b (xi.length+8)*tag a b x).length =
      (marker a b (xi.length+8)*tag a b y).length := by simp [length_mul, tag_length h]
  exact tag_injective h hne (mul_left_cancel (same_length_prefix hx hy hl))

def Primitive (w : FreeMonoid A) : Prop :=
  ∀ r : FreeMonoid A, ∀ m ≥ 2, w ≠ r^m

private theorem commute_proper_power {x y : FreeMonoid A}
    (hx : x ≠ 1) (hy : y ≠ 1) (h : Commute x y) :
    ∃ r : FreeMonoid A, ∃ m ≥ 2, x*y = r^m := by
  obtain ⟨r,m,n,h₁,h₂⟩ := commute_common_power _ _ h.eq
  have hm : m ≠ 0 := fun he => hx (by simp [h₁, he])
  have hn : n ≠ 0 := fun he => hy (by simp [h₂, he])
  exact ⟨r,m+n,by omega,by rw [h₁,h₂,pow_add]⟩

theorem long_blocks {u v : FreeMonoid A} (hu : u ≠ 1) (hv : v ≠ 1)
    (hn : ¬ Commute u v) {ell : ℕ} (h : v.length+2*u.length ≤ ell*u.length) :
    Primitive (u^ell*v) ∧ u^ell*v ≠ v*u^ell ∧ (u^ell*v).length = (v*u^ell).length := by
  have hp : 0 < u.length := Nat.pos_of_ne_zero (fun h => hu (length_eq_zero.mp h))
  have hn' : u^ell ≠ 1 := by
    intro he
    have hlen := congrArg FreeMonoid.length he
    simp only [len_pow, length_one] at hlen
    have he0 : ell = 0 := (Nat.mul_eq_zero.mp hlen).resolve_left hp.ne'
    rw [he0, Nat.zero_mul] at h
    omega
  have hpr : Primitive (u^ell*v) := fun r m hm => no_proper_power hu hn h hm
  refine ⟨hpr, ?_, by rw [length_mul, length_mul, Nat.add_comm]⟩
  intro he
  obtain ⟨r,m,hm,hr⟩ := commute_proper_power hn' hv he
  exact hpr r m hm hr

theorem rotation_self {w : FreeMonoid A} (hw : Primitive w) {j : ℕ}
    (hj : j < w.length) (he : w.toList.rotate j = w.toList) : j = 0 := by
  let x := ofList (w.toList.take j)
  let y := ofList (w.toList.drop j)
  have hxy : x*y = w := FreeMonoid.toList.injective (List.take_append_drop _ _)
  have hyx : y*x = w := FreeMonoid.toList.injective ((List.rotate_eq_drop_append_take hj.le).symm.trans he)
  by_contra! hj0
  have hx : x ≠ 1 := by
    intro h
    have hl := congrArg FreeMonoid.length h
    change (w.toList.take j).length = 0 at hl
    rw [List.length_take, min_eq_left (show j ≤ w.toList.length from hj.le)] at hl
    exact hj0 hl
  have hy : y ≠ 1 := by
    intro h
    have hl := congrArg FreeMonoid.length h
    change (w.toList.drop j).length = 0 at hl
    rw [List.length_drop, Nat.sub_eq_zero_iff_le] at hl
    exact (not_le_of_gt hj) hl
  obtain ⟨r,m,hm,hr⟩ := commute_proper_power hx hy (hxy.trans hyx.symm)
  exact hw r m hm (hxy.symm.trans hr)

theorem rotation_rigid {w : FreeMonoid A} (hw : Primitive w) {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length)
    (h : w.toList.rotate i = w.toList.rotate j) : i = j := by
  have helper {a b : ℕ} (hab : a ≤ b) (hb : b < w.length)
      (he : w.toList.rotate a = w.toList.rotate b) : a = b := by
    have hh : (w.toList.rotate (b-a)).rotate a = w.toList.rotate a := by
      rw [List.rotate_rotate, Nat.sub_add_cancel hab, ← he]
    have hp := rotation_self hw (show b-a < w.length by omega) (List.rotate_injective a hh)
    omega
  rcases le_total i j with h' | h'
  · exact helper h' hj h
  · exact (helper h' hi h.symm).symm

theorem phase_rigid {w : FreeMonoid A} (hw : Primitive w) (hd : 0 < w.length)
    {p q : ℕ} (h : ∀ j < w.length,
      w.toList[(p+j)%w.length]? = w.toList[(q+j)%w.length]?) :
    p%w.length = q%w.length := by
  have he : w.toList.rotate p = w.toList.rotate q := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < w.length
    · rw [List.getElem?_rotate hj, List.getElem?_rotate hj]
      simpa only [Nat.add_comm j] using h j hj
    · have hp : (w.toList.rotate p)[j]? = none :=
        List.getElem?_eq_none (by simpa only [List.length_rotate] using Nat.le_of_not_gt hj)
      have hq : (w.toList.rotate q)[j]? = none :=
        List.getElem?_eq_none (by simpa only [List.length_rotate] using Nat.le_of_not_gt hj)
      exact hp.trans hq.symm
  apply rotation_rigid hw (Nat.mod_lt _ hd) (Nat.mod_lt _ hd)
  change w.toList.rotate (p%w.toList.length) = w.toList.rotate (q%w.toList.length)
  rwa [List.rotate_mod, List.rotate_mod]

end P11.FixedTyping.LowerCodeWords
