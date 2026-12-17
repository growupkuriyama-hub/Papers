import P11.LowerEncodedMarkers

/-! Boundary fragments which contain their token identify the entire
source letter. At the exact token offset a prefix does not contain
it, while the suffix does. -/
namespace P11.FixedTyping.LowerTokenRecovery
open FreeMonoid LowerSourceParser LowerCodeWords LowerEncodedMarkers

variable {A : Type*}

private theorem tag_ext {a b : FreeMonoid A} (hl : a.length = b.length)
    {x y : Letter} (he : ∀ j < 2*a.length,
      (tag a b x).toList[j]? = (tag a b y).toList[j]?) :
    tag a b x = tag a b y := by
  apply FreeMonoid.toList.injective
  apply List.ext_getElem?
  intro j
  by_cases hj : j < 2*a.length
  · exact he j hj
  · have hx : (tag a b x).toList.length ≤ j := by
      change (tag a b x).length ≤ j
      rw [tag_length hl]
      omega
    have hy : (tag a b y).toList.length ≤ j := by
      change (tag a b y).length ≤ j
      rw [tag_length hl]
      omega
    rw [List.getElem?_eq_none hx, List.getElem?_eq_none hy]

theorem prefix_recovers_token {a b xi : FreeMonoid A} (hl : a.length = b.length)
    (hne : a ≠ b) {x y : Letter} {cut : ℕ} (hc : offset a xi ≤ cut)
    (he : (code a b xi x).toList.take cut = (code a b xi y).toList.take cut) : x = y := by
  apply tag_injective hl hne
  apply tag_ext hl
  intro j hj
  let m := marker a b (xi.length+8)
  have ht : m.length+j < cut := by
    dsimp [m,offset] at *
    rw [marker_length hl]
    simp only [Nat.add_mul] at *
    omega
  have hlk (z : Letter) : (code a b xi z).toList[m.length+j]? = (tag a b z).toList[j]? := by
    have h : j < (tag a b z).length := by simpa only [tag_length hl] using hj
    simpa only [code, m, mul_assoc] using segment_lookup m
      (tag a b z) (payload a xi z * tag a b z) h
  have h := congrArg (fun l : List A => l[m.length+j]?) he
  dsimp only at h
  rw [List.getElem?_take_of_lt ht, List.getElem?_take_of_lt ht, hlk x, hlk y] at h
  exact h

theorem suffix_recovers_token {a b xi : FreeMonoid A} (hl : a.length = b.length)
    (hne : a ≠ b) {x y : Letter} {cut : ℕ} (hc : cut ≤ offset a xi)
    (he : (code a b xi x).toList.drop cut = (code a b xi y).toList.drop cut) : x = y := by
  apply tag_injective hl hne
  apply tag_ext hl
  intro j hj
  let p (z : Letter) := marker a b (xi.length+8) * tag a b z * payload a xi z
  have hp (z : Letter) : (p z).length = offset a xi+xi.length*a.length := by
    simp only [p, offset, length_mul, marker_length hl, tag_length hl, payload_length, Nat.add_mul]
    omega
  let i := offset a xi+xi.length*a.length+j-cut
  have hi : cut+i = offset a xi+xi.length*a.length+j := by dsimp [i]; omega
  have h := congrArg (fun l : List A => l[i]?) he
  have hlk (z : Letter) :
      (code a b xi z).toList[offset a xi+xi.length*a.length+j]? = (tag a b z).toList[j]? := by
    have ht : j < (tag a b z).length := by simpa only [tag_length hl] using hj
    have hk := segment_lookup (p z) (tag a b z) (1 : FreeMonoid A) ht
    rw [hp z, mul_one] at hk
    exact hk
  simp only [List.getElem?_drop, hi, hlk] at h
  exact h

section Values
variable {M : Type*} [Monoid M]

private theorem pos_idem_pow (e : M) (he : e*e=e) {n : ℕ} (hn : 0 < n) : e^n=e := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero => exact pow_one e
  | succ m ih => rw [pow_succ, ih (Nat.succ_pos _), he]

theorem code_value (s : FreeMonoid A →* M) {a b xi : FreeMonoid A} {e k : M}
    (ha : s a = e) (hb : s b = e) (hxi : s xi = k)
    (he : e*e=e) (hk : k*k=k) (hek : e*k=k) (hke : k*e=k)
    (hd : 0 < a.length) (ht : 0 < xi.length) (x : Letter) :
    s (code a b xi x) = if x = .reduced then k else e := by
  have hr : 0 < xi.length+8 := by omega
  cases x <;> simp [code, marker, tag, payload, ha, hb, hxi,
    pos_idem_pow e he hr, pos_idem_pow e he ht, pos_idem_pow k hk hd, he, hek, hke]

theorem encode_value (s : FreeMonoid A →* M) {a b xi : FreeMonoid A} {e k : M}
    (hcode : ∀ x, s (code a b xi x) = if x = .reduced then k else e)
    (he : e*e=e) (hk : k*k=k) (hek : e*k=k) (hke : k*e=k) (w : List Letter) :
    s (encode a b xi w) = if w = [] then 1 else if .reduced ∈ w then k else e := by
  induction w with
  | nil => simp [encode]
  | cons x w ih =>
    simp only [encode, map_mul, hcode, ih, List.cons_ne_nil, if_false, List.mem_cons]
    by_cases hw : w = []
    · subst w
      cases x <;> simp
    · by_cases hm : Letter.reduced ∈ w
      · cases x <;> simp [hw, hm, he, hk, hek, hke]
      · cases x <;> simp [hw, hm, he, hk, hek, hke]

end Values
end P11.FixedTyping.LowerTokenRecovery
