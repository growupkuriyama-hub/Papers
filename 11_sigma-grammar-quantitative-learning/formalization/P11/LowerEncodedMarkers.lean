import P11.LowerMarkerSync

/-! Instantiate the positional certificate for literal concatenations
of the manuscript's exact three codewords. -/
namespace P11.FixedTyping.LowerEncodedMarkers

open FreeMonoid LowerSourceParser LowerCodeWords LowerCodePositions LowerMarkerSync
variable {A : Type*}

def encode (a b xi : FreeMonoid A) : List Letter → FreeMonoid A
  | [] => 1
  | x::w => code a b xi x * encode a b xi w

theorem encode_append (a b xi : FreeMonoid A) (u v : List Letter) :
    encode a b xi (u++v) = encode a b xi u * encode a b xi v := by
  induction u with
  | nil => simp [encode]
  | cons x w ih => simp [encode, ih, mul_assoc]

theorem encode_length {a b xi : FreeMonoid A} (h : a.length = b.length) (w : List Letter) :
    (encode a b xi w).length = w.length*width a xi := by
  induction w with
  | nil => simp [encode]
  | cons x w ih => simp [encode, code_length h, length_mul, ih, Nat.add_mul, Nat.add_comm]

theorem segment_lookup (p u s : FreeMonoid A) {i : ℕ} (hi : i < u.length) :
    (p*u*s).toList[p.length+i]? = u.toList[i]? := by
  rw [mul_assoc, toList_mul, List.getElem?_append_right (by
    change p.length ≤ p.length+i
    omega)]
  change (u*s).toList[p.length+i-p.length]? = _
  rw [show p.length+i-p.length = i by omega, toList_mul, List.getElem?_append_left hi]

theorem pow_lookup (a : FreeMonoid A) (r : ℕ) {i : ℕ} (hi : i < r*a.length) :
    (a^r).toList[i]? = a.toList[i%a.length]? := by
  induction r generalizing i with
  | zero => simp at hi
  | succ r ih =>
    rw [pow_succ', toList_mul]
    by_cases h : i < a.length
    · rw [List.getElem?_append_left h, Nat.mod_eq_of_lt h]
    · have hle := Nat.le_of_not_gt h
      rw [List.getElem?_append_right hle]
      change (a^r).toList[i-a.length]? = _
      rw [ih (by rw [Nat.succ_mul] at hi; omega), ← Nat.mod_eq_sub_mod hle]

theorem encode_split {a b xi : FreeMonoid A} {w : List Letter}
    {j : ℕ} (hj : j < w.length) :
    encode a b xi w = encode a b xi (w.take j) * code a b xi w[j] *
      encode a b xi (w.drop (j+1)) := by
  conv_lhs => rw [← List.take_append_drop j w, List.drop_eq_getElem_cons hj, encode_append]
  simp [encode, mul_assoc]

def read (a b xi : FreeMonoid A) (w : List Letter) (i : ℕ) : Option A :=
  (encode a b xi w).toList[i]?

theorem codeword_designates {a b xi : FreeMonoid A} (h : a.length = b.length)
    (w : List Letter) {j : ℕ} (hj : j < w.length) :
    let k := width a xi
    let r := xi.length+8
    BlockAt (read a b xi w) b (j*k) ∧ RepeatsAt (read a b xi w) a (j*k+a.length) (r*a.length) ∧
      BlockAt (read a b xi w) b (j*k+a.length+r*a.length) := by
  dsimp
  let p := encode a b xi (w.take j)
  let s := encode a b xi (w.drop (j+1))
  let t := tag a b w[j]
  let u := payload a xi w[j]
  let r := xi.length+8
  have hp : p.length = j*width a xi := by
    simp only [p, encode_length h, List.length_take, min_eq_left hj.le]
  have hl : encode a b xi w = p*b*(a^r)*b*(t*u*t*s) := by
    rw [encode_split hj]
    simp only [code, marker, p, s, t, u, r, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold read
    rw [← hp, hl]
    simpa only [mul_assoc] using segment_lookup p b ((a^r)*b*(t*u*t*s)) hi
  · intro i hi
    unfold read
    rw [← hp, hl]
    have h' : i < (a^r).length := by rw [len_pow, Nat.mul_comm]; exact hi
    have hq := segment_lookup (p*b) (a^r) (b*(t*u*t*s)) h'
    rw [length_mul, ← h, pow_lookup a r hi] at hq
    simpa only [mul_assoc] using hq
  · intro i hi
    unfold read
    rw [← hp, hl]
    have hq := segment_lookup (p*b*(a^r)) b (t*u*t*s) hi
    rw [length_mul, length_mul, ← h, len_pow, Nat.mul_comm a.length r] at hq
    exact hq

theorem actual_marker_start {a b xi : FreeMonoid A} (ha : Primitive a) (hd : 0 < a.length)
    (hl : a.length = b.length) (hne : a ≠ b) {w : List Letter} {p : ℕ}
    (hb : p+(xi.length+8)*a.length ≤ (encode a b xi w).length)
    (hr : RepeatsAt (read a b xi w) a p ((xi.length+8)*a.length)) :
    ∃ j < w.length, p = j*width a xi+a.length := by
  have hd' : a.length + (xi.length+8)*a.length ≤ width a xi := by
    simp only [width, Nat.add_mul]
    omega
  have hg : width a xi + 2*a.length ≤ 2*((xi.length+8)*a.length) := by
    simp only [width, Nat.add_mul]
    omega
  exact marker_start_unique ha hd hl hne hd' hg (by simpa only [encode_length hl] using hb)
    (fun _ hj => codeword_designates hl w hj) hr

theorem equal_factor_start_residue {a b xi : FreeMonoid A}
    (ha : Primitive a) (hd : 0 < a.length) (hl : a.length = b.length) (hne : a ≠ b)
    {u v : List Letter} {p q e j : ℕ}
    (h₁ : p+e ≤ (encode a b xi u).length)
    (h₂ : q+e ≤ (encode a b xi v).length)
    (ht₁ : p ≤ j*width a xi+offset a xi)
    (ht₂ : (j+1)*width a xi+offset a xi < p+e)
    (hsame : ∀ i < e, read a b xi u (p+i) = read a b xi v (q+i)) :
    p%width a xi = q%width a xi := by
  let k := width a xi
  let o := offset a xi
  let d := a.length
  let r := xi.length+8
  have ho : o < k := by
    dsimp [o, k, offset, width]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hd
  have hm : d+r*d ≤ o := by
    simp only [o, d, r, offset, Nat.add_mul]
    omega
  obtain ⟨hlo, hhi⟩ := covers_marker_between_tokens ho hm ht₁ ht₂
  have hj : j+1 < u.length := by
    have hb := h₁
    change p+e ≤ (encode a b xi u).length at hb
    rw [encode_length hl] at hb
    change p+e ≤ u.length*k at hb
    have hn : (j+1)*k < u.length*k := by omega
    exact lt_of_not_ge (fun h => not_lt_of_ge (Nat.mul_le_mul_right k h) hn)
  let t := (j+1)*k+d-p
  have hpt : p+t = (j+1)*k+d := by dsimp [t]; omega
  have ht : t+r*d ≤ e := by omega
  have hsrc : RepeatsAt (read a b xi u) a ((j+1)*k+d) (r*d) :=
    (codeword_designates hl u hj).2.1
  have hnew : RepeatsAt (read a b xi v) a (q+t) (r*d) := by
    intro i hi
    have hh := hsame (t+i) (by omega)
    rw [← hpt] at hsrc
    rw [← Nat.add_assoc, ← Nat.add_assoc] at hh
    exact hh.symm.trans (hsrc i hi)
  obtain ⟨l,_,hqt⟩ := actual_marker_start ha hd hl hne (show q+t+r*d ≤ _ by omega) hnew
  exact same_marked_offset hpt hqt

end P11.FixedTyping.LowerEncodedMarkers
