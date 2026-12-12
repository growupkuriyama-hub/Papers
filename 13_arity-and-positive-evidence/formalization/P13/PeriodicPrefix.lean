import P13.Reduction

/-! The local periodicity forced by lexicographic irreducibility:
at the first mismatch the three spellings have consistent signs.
The global scan bounding the number of runs is a separate step. -/
namespace P13

variable {A : Type*}

/-- The finite word matches the corresponding prefix of u^omega. -/
def PeriodicPrefix (u w : List A) (hu : 0<u.length) : Prop :=
  ∀ i (hi : i < w.length), w[i]'hi = u[i%u.length]'(Nat.mod_lt _ hu)

private theorem lex_of_first_diff [LT A] (x y : List A) (i : ℕ)
    (hx : i < x.length) (hy : i < y.length)
    (hpre : ∀ (j : ℕ) (hj : j < i), x[j]'(hj.trans hx)=y[j]'(hj.trans hy))
    (h : x[i] < y[i]) : List.Lex (· < ·) x y := by
  have he : x.take i=y.take i := by
    apply List.ext_getElem (by rw [List.length_take_of_le hx.le,List.length_take_of_le hy.le])
    intro j hjx hjy
    have hj : j < i := hjx.trans_le (List.length_take_le _ _)
    simpa only [List.getElem_take] using hpre j hj
  have hx' : x.take i ++ x[i]::x.drop (i+1) = x := by
    rw [← List.drop_eq_getElem_cons hx,List.take_append_drop]
  have hy' : y.take i ++ y[i]::y.drop (i+1) = y := by
    rw [← List.drop_eq_getElem_cons hy,List.take_append_drop]
  have hh := List.Lex.append_left (· < ·) (List.Lex.rel h :
    List.Lex (· < ·) (x[i]::x.drop (i+1)) (y[i]::y.drop (i+1))) (x.take i)
  rw [hx',he,hy'] at hh
  exact hh

private theorem delayed_matches (u w tail : List A) (hu : 0<u.length)
    (i : ℕ) (hi : i < w.length)
    (hpre : ∀ (j : ℕ) (hj : j < i), w[j]'(hj.trans hi) = u[j%u.length]'(Nat.mod_lt _ hu)) :
    (u++w++tail)[i]'(by simp; omega) = u[i%u.length]'(Nat.mod_lt _ hu) := by
  rw [List.getElem_append_left (as:=u++w) (bs:=tail) (by simp; omega)]
  by_cases h : i < u.length
  · rw [List.getElem_append_left (as:=u) (bs:=w) h]
    simp [Nat.mod_eq_of_lt h]
  · have hle : u.length ≤ i := Nat.le_of_not_gt h
    rw [List.getElem_append_right (as:=u) (bs:=w) hle]
    have hmod : (i-u.length)%u.length=i%u.length := by
      calc
        _ = (i-u.length+u.length)%u.length := (Nat.add_mod_right _ _).symm
        _ = i%u.length := congrArg (fun k => k%u.length) (Nat.sub_add_cancel hle)
    rw [hpre _ (by omega)]
    simp only [hmod]

/-- Arbitrary tails after the compared prefixes cannot affect the
comparison. This is what permits comparing the two changed blocks. -/
theorem mismatch_gives_orders [LinearOrder A] (u w : List A)
    (hu : 0<u.length) (h : ¬PeriodicPrefix u w hu) :
    (∀ p q, List.Lex (· < ·) (w++p) (u++w++q)) ∨
    (∀ p q, List.Lex (· < ·) (u++w++q) (w++p)) := by
  classical
  let fail (i : ℕ) := ∃ hi : i < w.length, w[i]'hi ≠ u[i%u.length]'(Nat.mod_lt _ hu)
  have hfail : ∃ i, fail i := by
    by_contra! hh
    apply h
    intro i hi
    exact not_ne_iff.mp (fun he => hh i ⟨hi,he⟩)
  let i := Nat.find hfail
  obtain ⟨hi,hne⟩ := Nat.find_spec hfail
  have hpre : ∀ (j : ℕ) (hj : j < i), w[j]'(hj.trans hi)=u[j%u.length]'(Nat.mod_lt _ hu) := by
    intro j hj
    exact not_ne_iff.mp (fun he => Nat.find_min hfail hj ⟨hj.trans hi,he⟩)
  have earlier (p q : List A) (j : ℕ) (hj : j < i) :
      (w++p)[j]'(by simp; omega) = (u++w++q)[j]'(by simp; omega) := by
    rw [List.getElem_append_left (as:=w) (bs:=p) (hj.trans hi),
      delayed_matches u w q hu j (hj.trans hi) (fun k hk => hpre k (hk.trans hj))]
    exact hpre j hj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    intro p q
    exact lex_of_first_diff _ _ i (by simp; omega) (by simp; omega) (earlier p q)
      (by rwa [List.getElem_append_left (as:=w) (bs:=p) hi,delayed_matches u w q hu i hi hpre])
  · right
    intro p q
    exact lex_of_first_diff _ _ i (by simp; omega) (by simp; omega) (fun j hj => (earlier p q j hj).symm)
      (by rwa [List.getElem_append_left (as:=w) (bs:=p) hi,delayed_matches u w q hu i hi hpre])

open P11.FixedTyping

theorem LoopCut.loop_nonempty (D : LoopCut A) : 0<D.u.toList.length := by
  have hp : 0<D.anchor.val.length :=
    Nat.pos_of_ne_zero (fun h => D.anchor.property (FreeMonoid.length_eq_zero.mp h))
  change 0<D.u.length
  rw [LoopCut.u,FreeMonoid.length_mul]
  omega

/-- The actual redex comparison from the paper. If the unchanged
spelling is irreducible, all letters of aQX match the period U. -/
theorem irreducible_triple_periodic [LinearOrder A] {cuts : Set (LoopCut A)}
    (D : LoopCut A) (hD : D ∈ cuts) (X Y l r : Word A)
    (hirr : ∀ z, ¬Decreasing cuts (l*(D.z 1*X*D.z 1*Y*D.z 1)*r) z) :
    PeriodicPrefix D.u.toList (D.anchor.val*D.post.val*X).toList D.loop_nonempty := by
  by_contra h
  obtain h | h := mismatch_gives_orders D.u.toList
    (D.anchor.val*D.post.val*X).toList D.loop_nonempty h
  · apply hirr _ ⟨Elementary.backward D hD X Y l r,?_⟩
    change List.Lex (· < ·) _ _
    have hh := List.Lex.append_left (· < ·)
      (h (D.z 2*Y*D.z 1*r).toList (D.z 1*Y*D.z 1*r).toList)
      (l*D.pre.val).toList
    simpa only [LoopCut.z,pow_zero,pow_one,pow_two,mul_one,FreeMonoid.toList_mul,List.append_assoc] using hh
  · apply hirr _ ⟨Elementary.forward D hD X Y l r,?_⟩
    change List.Lex (· < ·) _ _
    have hh := List.Lex.append_left (· < ·)
      (h (D.z 1*Y*D.z 1*r).toList (D.z 0*Y*D.z 1*r).toList)
      (l*D.pre.val*D.u).toList
    simpa only [LoopCut.z,pow_zero,pow_one,pow_two,mul_one,FreeMonoid.toList_mul,List.append_assoc] using hh

/-- A prefix of the infinite period consists of a whole power
and one proper prefix, as used in each step of the aligned scan. -/
theorem periodic_prefix_decompose (u w : List A) (hu : 0<u.length)
    (h : PeriodicPrefix u w hu) :
    ∃ k r : ℕ, r<u.length ∧
      FreeMonoid.ofList w=(FreeMonoid.ofList u)^k*FreeMonoid.ofList (u.take r) := by
  generalize hN : w.length=n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases hshort : w.length<u.length
    · have hEq : w=u.take w.length := by
        apply List.ext_getElem (List.length_take_of_le hshort.le).symm
        intro i hi _
        have hi' : i<u.length := hi.trans hshort
        simpa only [List.getElem_take,Nat.mod_eq_of_lt hi'] using h i hi
      refine ⟨0,w.length,hshort,?_⟩
      rw [pow_zero,one_mul,←hEq]
    · have hle : u.length≤w.length := Nat.le_of_not_gt hshort
      have hTake : w.take u.length=u := by
        apply List.ext_getElem (List.length_take_of_le hle)
        intro i _ hi
        simpa only [List.getElem_take,Nat.mod_eq_of_lt hi] using h i (hi.trans_le hle)
      let y := w.drop u.length
      have hly : y.length=w.length-u.length := List.length_drop
      have hy : y.length<n := by rw [hly,hN]; omega
      have hY : PeriodicPrefix u y hu := by
        intro i hi
        have hB : u.length+i<w.length := by rw [hly] at hi; omega
        simpa only [y,List.getElem_drop,Nat.add_mod_left] using h (u.length+i) hB
      obtain ⟨k,r,hr,he⟩ := ih y.length hy y hY rfl
      refine ⟨k+1,r,hr,?_⟩
      rw [pow_succ',mul_assoc,←he]
      apply FreeMonoid.toList.injective
      simp only [FreeMonoid.toList_ofList,FreeMonoid.toList_mul]
      rw [←hTake]
      exact (List.take_append_drop u.length w).symm

end P13
