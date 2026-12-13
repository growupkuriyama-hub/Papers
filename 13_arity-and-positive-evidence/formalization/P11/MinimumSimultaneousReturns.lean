import P11.MinimumAnchorSplice

/-! The simultaneous-return lemma used in the local-period
revision. Equal ambient prefixes yield equal *bare* intervals:
left stability permits cancellation back to the starting anchor.
No Rees coordinates or a commutative local group are needed. -/
namespace P11.FixedTyping.MinimumAnchorSplice

variable {S : Type*} [Semigroup S] [Finite S]

def endAnchor (a : S) (xs : List (Step S)) : S :=
  xs.foldl (fun _ p => p.anchor) a

omit [Finite S] in
theorem end_anchor_mem (K : MinimalIdeal S) {a : S} (ha : a ∈ K.carrier)
    (xs : List (Step S)) (h : ∀ p ∈ xs, p.anchor ∈ K.carrier) :
    endAnchor a xs ∈ K.carrier := by
  induction xs generalizing a with
  | nil => exact ha
  | cons p xs ih => exact ih (h p (by simp)) (fun q hq => h q (by simp [hq]))

/-- One can retract an arbitrary anchored prefix to its last anchor
by one left multiplication, separately for the two gap choices. -/
theorem retract_to_anchor (K : MinimalIdeal S) (a : S) (xs : List (Step S))
    (h : ∀ p ∈ xs, p.anchor ∈ K.carrier) (flag : Bool) :
    ∃ z : WithOne S, z*anchored a xs flag=((endAnchor a xs : S) : WithOne S) := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨1,by simp [endAnchor,anchored,values]⟩
  | append_singleton xs p ih =>
    have hp := h p (by simp)
    have he : (values [p] flag).prod=p.value flag := by simp [values]
    rw [anchored_append,he]
    unfold endAnchor
    rw [List.foldl_append]
    change ∃ z : WithOne S, z*(anchored a xs flag*p.value flag)=(p.anchor : WithOne S)
    unfold Step.value
    rw [←mul_assoc]
    obtain ⟨z,hz⟩ := K.common_right_anchor hp
      (anchored a xs flag*(if flag then p.newGap else p.oldGap)) 1
    exact ⟨z,by rw [hz,one_mul]⟩

private theorem repeated_prefixes (K : MinimalIdeal S) {a : S} (ha : a ∈ K.carrier)
    (xs : List (Step S)) (hN : (Nat.card K.carrier)^2≤xs.length) :
    ∃ i j, i<j ∧ j≤xs.length ∧
      ∀ flag, anchored a (xs.take i) flag=anchored a (xs.take j) flag := by
  classical
  letI := Fintype.ofFinite K.carrier
  let val (i : ℕ) (b : Bool) := Classical.choose (anchored_mem K ha (xs.take i) b)
  have hv (i : ℕ) (b : Bool) : ((val i b).val : WithOne S)=anchored a (xs.take i) b :=
    Classical.choose_spec (anchored_mem K ha (xs.take i) b)
  let f : Fin (xs.length+1) → K.carrier × K.carrier := fun i => (val i.val false,val i.val true)
  have hc : Fintype.card (K.carrier × K.carrier)≤xs.length := by
    simpa [Fintype.card_prod,pow_two,Nat.card_eq_fintype_card] using hN
  have hf : ¬Function.Injective f := by
    intro hh
    have hn := Fintype.card_le_of_injective f hh
    rw [Fintype.card_fin] at hn
    omega
  simp only [Function.Injective,not_forall] at hf
  obtain ⟨i,j,he,hne⟩ := hf
  have hlt : i.val < j.val ∨ j.val < i.val := by
    by_contra h
    exact hne (Fin.ext (by omega))
  have hi := i.isLt
  have hj := j.isLt
  have hh (b : Bool) : anchored a (xs.take i.val) b=anchored a (xs.take j.val) b := by
    rw [←hv,←hv]
    cases b
    · exact congrArg (fun p : K.carrier × K.carrier => (p.1.val : WithOne S)) he
    · exact congrArg (fun p : K.carrier × K.carrier => (p.2.val : WithOne S)) he
  rcases hlt with hij | hji
  · exact ⟨i.val,j.val,hij,by omega,hh⟩
  · exact ⟨j.val,i.val,hji,by omega,fun flag => (hh flag).symm⟩

/-- Both bare products along a nonempty contiguous interval equal
its starting anchor. The two evaluations use the same anchors
and are allowed to use arbitrary old and new gap values. -/
theorem simultaneous_anchor_returns (K : MinimalIdeal S) {a : S} (ha : a ∈ K.carrier)
    (xs : List (Step S)) (hs : ∀ p ∈ xs, p.anchor ∈ K.carrier)
    (hN : (Nat.card K.carrier)^2≤xs.length) :
    ∃ i j, i<j ∧ j≤xs.length ∧
      ∀ flag, anchored (endAnchor a (xs.take i)) ((xs.take j).drop i) flag =
        ((endAnchor a (xs.take i) : S) : WithOne S) := by
  obtain ⟨i,j,hij,hj,h⟩ := repeated_prefixes K ha xs hN
  refine ⟨i,j,hij,hj,fun flag => ?_⟩
  let u := xs.take i
  let v := (xs.take j).drop i
  have he : u++v=xs.take j := by
    simpa only [u,v,List.take_take,Nat.min_eq_left hij.le] using List.take_append_drop i (xs.take j)
  have hh : anchored a u flag=anchored a (u++v) flag := by rw [he]; exact h flag
  rw [anchored_append] at hh
  obtain ⟨z,hz⟩ := retract_to_anchor K a u (fun p hp => hs p (List.mem_of_mem_take hp)) flag
  have hz' := congrArg (fun w => z*w) hh
  dsimp only at hz'
  rw [←mul_assoc,hz] at hz'
  exact hz'.symm

/-- The equality stated in the manuscript's new Lemma 5.1. -/
theorem simultaneous_returns (K : MinimalIdeal S) {a : S} (ha : a ∈ K.carrier)
    (xs : List (Step S)) (hs : ∀ p ∈ xs, p.anchor ∈ K.carrier)
    (hN : (Nat.card K.carrier)^2≤xs.length) :
    ∃ i j, i<j ∧ j≤xs.length ∧
      anchored (endAnchor a (xs.take i)) ((xs.take j).drop i) false =
      anchored (endAnchor a (xs.take i)) ((xs.take j).drop i) true := by
  obtain ⟨i,j,hij,hj,h⟩ := simultaneous_anchor_returns K ha xs hs hN
  exact ⟨i,j,hij,hj,(h false).trans (h true).symm⟩

end P11.FixedTyping.MinimumAnchorSplice
