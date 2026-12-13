import P11.LowerPhysicalCuts

/-! Literal substitutability of the actual encoded source language,
with both arbitrary physical cuts allowed inside codewords. -/
namespace P11.FixedTyping.LowerPhysicalExchange
open FreeMonoid LowerCodeWords LowerEncodedMarkers LowerTokenLists LowerSourceParser
open LowerPhysicalCuts LowerPhysicalCuts.Layout LowerLogicalExchange
variable {A : Type*}

private theorem prefix_read {a b xi l x r : FreeMonoid A} {w : List Letter}
    (h : encode a b xi w = l*x*r) {i : ℕ} (hi : i < l.length) :
    read a b xi w i = l.toList[i]? := by
  unfold LowerEncodedMarkers.read
  rw [h]
  simpa only [one_mul, length_one, Nat.zero_add, mul_assoc] using
    (segment_lookup (1 : FreeMonoid A) l (x*r) hi)

private theorem middle_read {a b xi l x r : FreeMonoid A} {w : List Letter}
    (h : encode a b xi w = l*x*r) {i : ℕ} (hi : i < x.length) :
    read a b xi w (l.length+i) = x.toList[i]? := by
  unfold LowerEncodedMarkers.read
  rw [h]
  exact segment_lookup l x r hi

private theorem suffix_read {a b xi l x r : FreeMonoid A} {w : List Letter}
    (h : encode a b xi w = l*x*r) {i : ℕ} (hi : i < r.length) :
    read a b xi w (l.length+x.length+i) = r.toList[i]? := by
  unfold LowerEncodedMarkers.read
  rw [h]
  simpa only [mul_one,length_mul] using (segment_lookup (l*x) r (1 : FreeMonoid A) hi)

private theorem raw_fragments {z l x r : FreeMonoid A} (h : z = l*x*r) :
    takeWord z l.length = l ∧ sliceWord z l.length x.length = x ∧
    dropWord z (l.length+x.length) = r := by
  rw [h]
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc,takeWord_prod]
  · rw [sliceWord,mul_assoc,dropWord_prod,takeWord_prod]
  · rw [← length_mul,dropWord_prod]

theorem literal_replacement {a b xi : FreeMonoid A} (ha : Primitive a) (hd : 0 < a.length)
    (hl : a.length = b.length) (hne : a ≠ b) {n : ℕ} {u v w : List Letter}
    (hU : Word n u) (hV : Word n v) (hW : Word n w)
    {left x y right left' right' : FreeMonoid A}
    (hu : encode a b xi u = left*x*right) (hv : encode a b xi v = left*y*right)
    (hw : encode a b xi w = left'*x*right') :
    ∃ z, Word n z ∧ encode a b xi z = left'*y*right' := by
  let k := width a xi
  let o := offset a xi
  have ho : o < k := offset_lt_width hd
  let p := left.length
  let e := x.length
  let e' := y.length
  let f := right.length
  let q := left'.length
  let g := right'.length
  have huL : p+e+f = (encode a b xi u).length := by rw [hu]; simp [p,e,f,length_mul]
  have hvL : p+e'+f = (encode a b xi v).length := by rw [hv]; simp [p,e',f,length_mul]
  have hwL : q+e+g = (encode a b xi w).length := by rw [hw]; simp [q,e,g,length_mul]
  have hpre : ∀ i < p, read a b xi u i = read a b xi v i :=
    fun _ hi => (prefix_read hu hi).trans (prefix_read hv hi).symm
  have hsuf : ∀ i < f, read a b xi u (p+e+i) = read a b xi v (p+e'+i) :=
    fun _ hi => (suffix_read hu hi).trans (suffix_read hv hi).symm
  have hmid : ∀ i < e, read a b xi u (p+i) = read a b xi w (q+i) :=
    fun _ hi => (middle_read hu hi).trans (middle_read hw hi).symm
  rcases source_replacement ha hd hl hne hU hV hW huL hvL hwL hpre hsuf hmid with hEq |
    ⟨hVar,hVar',hlef,hrig,hWord⟩
  · have hEq' : x = y := mul_left_cancel (mul_right_cancel (hu.symm.trans (hEq.symm ▸ hv)))
    exact ⟨w,hW,by rw [← hEq']; exact hw⟩
  have hUX : p+e ≤ (encode a b xi u).length := by omega
  have hWX : q+e ≤ (encode a b xi w).length := by omega
  have hTok := varied_middle_tokens_invariant ha hd hl hne hUX hWX hVar hmid
  have hwu : q+e ≤ w.length*k := hWX.trans_eq (encode_length hl w)
  have huu : p+e ≤ u.length*k := hUX.trans_eq (encode_length hl u)
  have hvu : p+e' ≤ v.length*k := by
    have h' := hvL.trans (encode_length hl v)
    change p+e'+f = v.length*k at h'
    omega
  obtain ⟨U⟩ := layout_of_two_tokens ho huu (consecutive_tokens_of_varied hVar)
  obtain ⟨V⟩ := layout_of_two_tokens ho hvu (consecutive_tokens_of_varied hVar')
  obtain ⟨W⟩ := layout_of_two_tokens ho hwu (consecutive_tokens_of_varied (hTok ▸ hVar))
  have hα : U.α = V.α := U.left_residue.symm.trans V.left_residue
  have hα' : U.α = W.α := U.left_residue.symm.trans (hlef.trans W.left_residue)
  have hr : (p+e) % k = (p+e') % k :=
    LowerCodePositions.same_right_residue (huL.trans (encode_length hl u))
      (hvL.trans (encode_length hl v))
  have hβ : U.β = V.β := U.right_phase_eq V hr
  have hβ' : U.β = W.β := U.right_phase_eq W (hr.trans hrig.symm)
  have lU : U.literalPre a b xi = left :=
    (U.split_prefix hl rfl).symm.trans (raw_fragments hu).1
  have lV : V.literalPre a b xi = left :=
    (V.split_prefix hl rfl).symm.trans (raw_fragments hv).1
  have lW : W.literalPre a b xi = left' :=
    (W.split_prefix hl rfl).symm.trans (raw_fragments hw).1
  have rU : U.literalPost a b xi = right :=
    (U.split_suffix hl rfl).symm.trans (raw_fragments hu).2.2
  have rV : V.literalPost a b xi = right :=
    (V.split_suffix hl rfl).symm.trans (raw_fragments hv).2.2
  have rW : W.literalPost a b xi = right' :=
    (W.split_suffix hl rfl).symm.trans (raw_fragments hw).2.2
  have mU : U.literalMid a b xi = x := by
    rw [← U.split_middle hl rfl, Nat.add_sub_cancel_left]
    exact (raw_fragments hu).2.1
  have mV : V.literalMid a b xi = y := by
    rw [← V.split_middle hl rfl, Nat.add_sub_cancel_left]
    exact (raw_fragments hv).2.1
  have mW : W.literalMid a b xi = x := by
    rw [← W.split_middle hl rfl, Nat.add_sub_cancel_left]
    exact (raw_fragments hw).2.1
  obtain ⟨z,hz⟩ := Layout.glue hl hne U V W hα hα' hβ hβ' (lU.trans lV.symm)
    (rU.trans rV.symm) (mU.trans mW.symm)
  rw [lW,mV,rW] at hz
  have hzL : q+e'+g = (encode a b xi z).length := by rw [hz]; simp [q,e',g,length_mul]
  have hz' : q+e' ≤ (encode a b xi z).length := by omega
  have hv' : p+e' ≤ (encode a b xi v).length := by omega
  have hP : tokens k o w 0 q = tokens k o z 0 q :=
    prefix_tokens_agree hd hl hne (by omega) (by omega)
      (fun _ hi => (prefix_read hw hi).trans (prefix_read hz hi).symm)
  have hM : tokens k o v p e' = tokens k o z q e' :=
    varied_middle_tokens_invariant ha hd hl hne hv' hz' hVar'
      (fun _ hi => (middle_read hv hi).trans (middle_read hz hi).symm)
  have hR : tokens k o w (q+e) g = tokens k o z (q+e') g :=
    suffix_tokens_agree hd hl hne hwL hzL
      (fun _ hi => (suffix_read hw hi).trans (suffix_read hz hi).symm)
  rw [hP,hM,hR,partition_tokens ho (hzL.trans (encode_length hl z))] at hWord
  exact ⟨z,hWord,hz⟩

def encodedLang (a b xi : FreeMonoid A) (n : ℕ) : Set (FreeMonoid A) :=
  {s | ∃ w, Word n w ∧ encode a b xi w = s}

theorem encodedLang_substitutable {a b xi : FreeMonoid A} (ha : Primitive a)
    (hd : 0 < a.length) (hl : a.length = b.length) (hne : a ≠ b) {n : ℕ}
    {l x y r : FreeMonoid A} (hx : l*x*r ∈ encodedLang a b xi n)
    (hy : l*y*r ∈ encodedLang a b xi n) :
    WordDist (encodedLang a b xi n) x y := by
  obtain ⟨u,hu,ex⟩ := hx
  obtain ⟨v,hv,ey⟩ := hy
  intro l' r'
  constructor
  · rintro ⟨w,hw,ew⟩
    exact literal_replacement ha hd hl hne hu hv hw ex ey ew
  · rintro ⟨w,hw,ew⟩
    exact literal_replacement ha hd hl hne hv hu hw ey ex ew

end P11.FixedTyping.LowerPhysicalExchange
