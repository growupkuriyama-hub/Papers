import P13.LowerTagRecovery

/-! Recover a whole section of source symbols when neither boundary
token is completely visible. For the first symbol use the last tag;
for every later symbol use its first tag. -/
namespace P13.Lower
open P11.FixedTyping.LowerEncodedMarkers (segment_lookup)
open FreeMonoid

variable {A : Type*}

theorem word_code_read {a b xi : Word A} (h : a.length=b.length)
    {w : List Source} {j i : ℕ} (hj : j<w.length) (hi : i<width a xi) :
    (encode a b xi w).toList[j*width a xi+i]?=(code a b xi w[j]).toList[i]? := by
  let p := encode a b xi (w.take j)
  have hP : p.length=j*width a xi := by
    simp only [p,encode_length h,List.length_take,min_eq_left hj.le]
  rw [←hP,encode_split hj]
  exact segment_lookup p (code a b xi w[j]) (encode a b xi (w.drop (j+1)))
    (by rwa [code_length h])

theorem clipped_band_injective {a b xi : Word A} (he : a.length=b.length)
    (hne : a≠b) (hd : 0<a.length)
    {x y : List Source} (hSame : y.length=x.length) (hLen : 2 ≤ x.length)
    {lo hi : ℕ} (hLo : lo ≤ (2*xi.length+12+5)*a.length)
    (hHi : x.length*width a xi-3*a.length ≤ hi)
    (observed : ∀ t, lo ≤ t → t<hi →
      (encode a b xi x).toList[t]?=(encode a b xi y).toList[t]?) : x=y := by
  let r := 2*xi.length+12
  let d := a.length
  let k := width a xi
  have hK : 0<k := Nat.mul_pos (by simp [k,width]) hd
  have eK : k=(r+8+xi.length)*d := rfl
  apply List.ext_getElem hSame.symm
  intro j hx hy
  let offset := if j=0 then (r+5+xi.length)*d else (r+2)*d
  have hLocal (u : ℕ) (hu : u<3*d) : offset+u<k := by
    by_cases hj : j=0
    · simp only [offset,if_pos hj,eK,Nat.add_mul]; omega
    · simp only [offset,if_neg hj,eK,Nat.add_mul]; omega
  have hVis (u : ℕ) (hu : u<3*d) : lo ≤ j*k+(offset+u) ∧ j*k+(offset+u)<hi := by
    have hJ : (j+1)*k ≤ x.length*k := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hx)
    rw [Nat.add_mul,Nat.one_mul] at hJ
    change lo ≤ j*k+(offset+u) ∧ j*k+(offset+u)<hi
    change lo ≤ (r+5)*d at hLo
    change x.length*k-3*d ≤ hi at hHi
    by_cases hj : j=0
    · have h2 : 2*k ≤ x.length*k := Nat.mul_le_mul_right _ hLen
      rw [Nat.two_mul] at h2
      have e : 3*d ≤ k := by rw [eK,Nat.add_mul,Nat.add_mul]; omega
      have heq : offset=(r+5+xi.length)*d := if_pos hj
      have hLoc := hLocal u hu
      have hLower : lo ≤ (r+5+xi.length)*d := hLo.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
      have hLeft : lo ≤ offset+u := by rw [heq]; omega
      have hRight : offset+u<hi := by omega
      simpa only [hj,Nat.zero_mul,Nat.zero_add] using And.intro hLeft hRight
    · have hLo' : lo ≤ k := by rw [eK]; simp only [Nat.add_mul] at *; omega
      have hJ' : k ≤ j*k := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right k (Nat.pos_of_ne_zero hj)
      simp only [offset,if_neg hj]
      have hX : (r+2)*d+u+3*d<k := by rw [eK]; simp only [Nat.add_mul]; omega
      omega
  apply visible_tag he hne (q:=offset)
  · by_cases hj : j=0
    · exact Or.inr (if_pos hj)
    · exact Or.inl (if_neg hj)
  · intro u hu
    have hv := hVis u hu
    exact (word_code_read he hx (hLocal u hu)).symm.trans
      ((observed _ hv.1 hv.2).trans (word_code_read he hy (hLocal u hu)))

end P13.Lower
