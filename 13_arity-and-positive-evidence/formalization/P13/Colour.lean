import P13.LoopMove

/-! The internal-position pigeonhole step for the uniform reduction.
The two surrounding morphism values are of positive words, not of
the empty word. The proof allows consecutive copies of the letter. -/
namespace P13

open P11.FixedTyping

variable {A S : Type*} [Semigroup S]

private def pos (w : List A) (h : w ≠ []) : PosWord A :=
  ⟨FreeMonoid.ofList w,fun e => h (FreeMonoid.ofList.injective e)⟩

private abbrev Interior (w : List A) := Fin (w.length-2)

private def before (w : List A) (i : Interior w) : PosWord A :=
  pos (w.take (i.val+1)) (by
    intro h
    have hi := i.isLt
    have hlen := congrArg List.length h
    rw [List.length_take_of_le (by omega)] at hlen
    simp at hlen)

private def after (w : List A) (i : Interior w) : PosWord A :=
  pos (w.drop (i.val+2)) (by
    intro h
    have hi := i.isLt
    have hlen := congrArg List.length h
    simp only [List.length_drop,List.length_nil] at hlen
    omega)

private def charAt (w : List A) (i : Interior w) : A :=
  w[i.val+1]'(by have := i.isLt; omega)

private def colour (s : PosWord A →ₙ* S) (w : List A) (i : Interior w) : A × S × S :=
  (charAt w i,s (before w i),s (after w i))

private theorem colour_collision [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) (w : List A)
    (h : 3+Fintype.card A*Fintype.card S^2≤w.length) :
    ∃ i j : Interior w, i.val<j.val ∧ colour s w i=colour s w j := by
  classical
  have hNo : ¬ Function.Injective (colour s w) := by
    intro hi
    have hh := Fintype.card_le_of_injective _ hi
    simp only [Interior,Fintype.card_fin,Fintype.card_prod,pow_two] at hh h
    omega
  by_contra! hp
  apply hNo
  intro i j hij
  rcases lt_trichotomy i.val j.val with hl | he | hr
  · exact (hp i j hl hij).elim
  · exact Fin.ext he
  · exact (hp j i hr hij.symm).elim

private def cutAt (w : List A) (i j : Interior w) : LoopCut A :=
  ⟨before w i, pos [charAt w i] (List.cons_ne_nil _ _),
    FreeMonoid.ofList ((w.take (j.val+1)).drop (i.val+2)), after w j⟩

set_option maxHeartbeats 350000 in
private theorem cutAt_sound (s : PosWord A →ₙ* S) (w : List A) (i j : Interior w)
    (hij : i.val < j.val) (hc : colour s w i = colour s w j) :
    (cutAt w i j).anchor.val.length = 1 ∧
      (cutAt w i j).z 1 = FreeMonoid.ofList w ∧ (cutAt w i j).Agrees s := by
  have hi := i.isLt
  have hj := j.isLt
  let a := charAt w i
  let mid := (w.take (j.val+1)).drop (i.val+2)
  have ha : charAt w j=a := (congrArg Prod.fst hc).symm
  have hjlen : (w.take (j.val+1)).length=j.val+1 := List.length_take_of_le (by omega)
  have hleft : w.take (j.val+1)=w.take (i.val+1)++[a]++mid := by
    have ht := List.take_append_drop (i.val+2) (w.take (j.val+1))
    rw [List.take_take,Nat.min_eq_left (by omega),List.take_succ_eq_append_getElem (by omega)] at ht
    exact ht.symm
  have hright : w.drop (i.val+2)=mid++[a]++w.drop (j.val+2) := by
    have ht := congrArg (List.drop (i.val+2)) (List.take_append_drop (j.val+1) w)
    have hle : i.val+2 ≤ (w.take (j.val+1)).length := by rw [hjlen]; omega
    change ((w.take (j.val+1))++w.drop (j.val+1)).drop (i.val+2)=w.drop (i.val+2) at ht
    rw [List.drop_append_of_le_length hle,List.drop_eq_getElem_cons (i:=j.val+1) (by omega)] at ht
    change mid++charAt w j::w.drop (j.val+2)=_ at ht
    simpa only [ha,List.singleton_append,List.append_assoc] using ht.symm
  have hraw : w = w.take (i.val+1)++[a]++mid++[a]++w.drop (j.val+2) := by
    have ht := List.take_append_drop (j.val+1) w
    rw [List.drop_eq_getElem_cons (by omega),hleft] at ht
    change _ ++ charAt w j :: _ = _ at ht
    simpa only [ha,List.singleton_append,List.append_assoc] using ht.symm
  let D := cutAt w i j
  have hbefore : D.leftLong = before w j := by
    apply Subtype.ext
    apply FreeMonoid.toList.injective
    simpa only [D,cutAt,LoopCut.leftLong,LoopCut.u,before,pos,FreeMonoid.toList_mul,
      FreeMonoid.toList_ofList,List.append_assoc] using hleft.symm
  have hafter : D.rightLong = after w i := by
    apply Subtype.ext
    apply FreeMonoid.toList.injective
    simpa only [D,cutAt,LoopCut.rightLong,LoopCut.v,after,pos,FreeMonoid.toList_mul,
      FreeMonoid.toList_ofList,List.append_assoc] using hright.symm
  have hZ : D.z 1=FreeMonoid.ofList w := by
    apply FreeMonoid.toList.injective
    simpa only [D,cutAt,LoopCut.z,LoopCut.u,pow_one,before,after,pos,FreeMonoid.toList_mul,
      FreeMonoid.toList_ofList,List.append_assoc] using hraw.symm
  refine ⟨rfl,hZ,?_⟩
  constructor
  · rw [hbefore]
    exact congrArg (fun p : A×S×S => p.2.1) hc
  · rw [hafter]
    exact congrArg (fun p : A×S×S => p.2.2) hc

/-- A block of manuscript length has a valid pair of cuts. -/
theorem exists_loop_cut [Fintype A] [Fintype S] (s : PosWord A →ₙ* S)
    (w : List A) (h : 3+Fintype.card A*Fintype.card S^2≤w.length) :
    ∃ D : LoopCut A, D.anchor.val.length=1 ∧ D.z 1=FreeMonoid.ofList w ∧ D.Agrees s := by
  obtain ⟨i,j,hij,hc⟩ := colour_collision s w h
  exact ⟨cutAt w i j, cutAt_sound s w i j hij hc⟩

private def orderedPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i,j)

private theorem mem_orderedPairs {n : ℕ} (i j : Fin n) :
    (i,j) ∈ orderedPairs n := by
  apply List.mem_flatMap.mpr
  exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩

private def seekPair [DecidableEq A] [DecidableEq S] (s : PosWord A →ₙ* S)
    (w : List A) : Option (Interior w × Interior w) :=
  (orderedPairs (w.length-2)).find? fun (i,j) =>
    decide (i.val < j.val ∧ colour s w i = colour s w j)

/-- Enumerate ordered interior positions and retain the first equal-colour pair. -/
def selectCut [DecidableEq A] [DecidableEq S] (s : PosWord A →ₙ* S) (w : List A) :
    Option (LoopCut A) :=
  (seekPair s w).map fun (i,j) => cutAt w i j

theorem selectCut_sound [DecidableEq A] [DecidableEq S] (s : PosWord A →ₙ* S)
    {w : List A} {D : LoopCut A} (h : selectCut s w = some D) :
    D.anchor.val.length = 1 ∧ D.z 1 = FreeMonoid.ofList w ∧ D.Agrees s := by
  unfold selectCut at h
  cases hseek : seekPair s w with
  | none => simp [hseek] at h
  | some ij =>
    obtain ⟨i,j⟩ := ij
    rw [hseek] at h
    change some (cutAt w i j) = some D at h
    have hd : cutAt w i j = D := Option.some.inj h
    subst D
    unfold seekPair at hseek
    have hp := (List.find?_eq_some_iff_append.mp hseek).1
    have hc : i.val < j.val ∧ colour s w i = colour s w j := of_decide_eq_true hp
    exact cutAt_sound s w i j hc.1 hc.2

theorem selectCut_exists [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) (w : List A) (h : 3+Fintype.card A*Fintype.card S^2≤w.length) :
    ∃ D, selectCut s w = some D := by
  obtain ⟨i,j,hij,hc⟩ := colour_collision s w h
  unfold selectCut
  cases hseek : seekPair s w with
  | none =>
    unfold seekPair at hseek
    have hb := List.find?_eq_none.mp hseek (i,j) (mem_orderedPairs i j)
    exact (hb (decide_eq_true ⟨hij,hc⟩)).elim
  | some ij => exact ⟨_,rfl⟩

end P13
