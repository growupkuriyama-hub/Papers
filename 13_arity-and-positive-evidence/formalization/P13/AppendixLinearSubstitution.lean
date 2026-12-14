import P13.AppendixLinearMarkers

/-! All sublanguages of the Appendix A.2 family are substitutable
even with trivial typing. If no exterior marker is present, both
exteriors are individually forced by the two interior offsets. -/
namespace P13.AppendixLinear
open P11.FixedTyping
variable {A : Type*} [DecidableEq A]

theorem two_cut (d : A) (p x r : List A) :
    markAt d 0 (p++x++r)=
      markAt d 0 p ++ (markAt d 0 x).map (· + p.length) ++ (markAt d 0 r).map (· + (p++x).length) := by
  rw [mark_append,mark_append,←zero_add p.length,mark_shift,←zero_add (p++x).length,mark_shift]

theorem no_exterior_forces {a d : A} (hne : a≠d) (M q : ℕ) {i j : ℕ} (hi : i≤q) (hj : j≤q)
    {p x r p' r' : List A} (h : p++x++r=targetWord a d M q i)
    (h' : p'++x++r'=targetWord a d M q j)
    (hp : markAt d 0 p=[]) (hr : markAt d 0 r=[]) : p=p' ∧ r=r' := by
  have hX : (markAt d 0 x).map (·+p.length)=[i,width M q-1-i] := by
    have hM := congrArg (markAt d 0) h
    rw [two_cut,word_marks hne _ _ _ hi,hp,hr] at hM
    simpa using hM
  have hLenX : (markAt d 0 x).length=2 := by
    simpa using congrArg List.length hX
  have hM := congrArg (markAt d 0) h'
  rw [two_cut,word_marks hne _ _ _ hj] at hM
  have hLengths := congrArg List.length hM
  simp only [List.length_append,List.length_map,hLenX,List.length_cons,List.length_nil] at hLengths
  have hp' : markAt d 0 p'=[] := List.eq_nil_of_length_eq_zero (by omega)
  have hr' : markAt d 0 r'=[] := List.eq_nil_of_length_eq_zero (by omega)
  have hX' : (markAt d 0 x).map (·+p'.length)=[j,width M q-1-j] := by
    simpa [hp',hr'] using hM
  cases hx : markAt d 0 x with
  | nil => rw [hx] at hLenX; contradiction
  | cons a0 l =>
    cases hl : l with
    | nil => simp [hx,hl] at hLenX
    | cons a1 rest =>
      have hR : rest=[] := List.eq_nil_of_length_eq_zero (by simp only [hx,hl,List.length_cons] at hLenX; omega)
      rw [hx,hl,hR] at hX hX'
      simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hX hX'
      have hi' : i=j := by unfold width at *; omega
      have hP : p.length=p'.length := by omega
      have he : p++(x++r)=p'++(x++r') := by
        subst j
        simpa only [List.append_assoc] using h.trans h'.symm
      obtain ⟨hp,hr⟩ := List.append_inj he hP
      exact ⟨hp,List.append_cancel_left hr⟩

def family (a d : A) (M q : ℕ) : Set (Word A) :=
  {w | ∃ i≤q,w=FreeMonoid.ofList (targetWord a d M q i)}

omit [DecidableEq A] in
theorem finite_family (a d : A) (M q : ℕ) : (family a d M q).Finite := by
  have he : family a d M q =
      Set.range (fun i : Fin (q+1) => FreeMonoid.ofList (targetWord a d M q i.val)) := by
    ext w
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,Nat.lt_succ_of_le hi⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,Nat.le_of_lt_succ i.isLt,rfl⟩
  exact he ▸ Set.finite_range _

theorem factors_have_equal_contexts {a d : A} (hne : a≠d) (M q : ℕ)
    {X Y : Word A} {L : Set (Word A)} (hL : L ⊆ family a d M q)
    {p r : Word A} (hX : p*X*r∈L) (hY : p*Y*r∈L) :
    WordDist L X Y := by
  have hXL := hL hX
  have hYL := hL hY
  obtain ⟨i,hi,heX⟩ := hXL
  obtain ⟨j,hj,heY⟩ := hYL
  have hx : p.toList++X.toList++r.toList=targetWord a d M q i := congrArg FreeMonoid.toList heX
  have hy : p.toList++Y.toList++r.toList=targetWord a d M q j := congrArg FreeMonoid.toList heY
  by_cases hP : markAt d 0 p.toList≠[] ∨ markAt d 0 r.toList≠[]
  · have he := FreeMonoid.toList.injective (exterior_marker_forces hne M q hi hj hx hy hP)
    subst Y
    exact WordDist.refl (L:=L) X
  · have hp : markAt d 0 p.toList=[] := by simpa using (not_or.mp hP).1
    have hr : markAt d 0 r.toList=[] := by simpa using (not_or.mp hP).2
    intro p' r'
    constructor
    · intro h
      obtain ⟨k,hk,he⟩ := hL h
      have hv : p'.toList++X.toList++r'.toList=targetWord a d M q k := congrArg FreeMonoid.toList he
      obtain ⟨hh,hh'⟩ := no_exterior_forces hne M q hi hk hx hv hp hr
      rwa [←FreeMonoid.toList.injective hh,←FreeMonoid.toList.injective hh']
    · intro h
      obtain ⟨k,hk,he⟩ := hL h
      have hv : p'.toList++Y.toList++r'.toList=targetWord a d M q k := congrArg FreeMonoid.toList he
      obtain ⟨hh,hh'⟩ := no_exterior_forces hne M q hj hk hy hv hp hr
      rwa [←FreeMonoid.toList.injective hh,←FreeMonoid.toList.injective hh']

theorem all_subsets_substitutable {S : Type*} [Semigroup S] (s : PosWord A→ₙ* S)
    {a d : A} (hne : a≠d) (M q : ℕ)
    {L : Set (Word A)} (hL : L⊆family a d M q) : SubOne L s := by
  intro X Y hTy hShared
  obtain ⟨p,r,hX,hY⟩ := hShared
  exact factors_have_equal_contexts hne M q hL hX hY

end P13.AppendixLinear
