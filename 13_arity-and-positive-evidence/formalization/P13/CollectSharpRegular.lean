import P13.CollectGrowth

/-! A fixed regular codomain with growth degree one per block, for the
actual collecting scan of Paper 13. -/
namespace P13.Collect

open P11.FixedTyping

variable {A S : Type*} [Semigroup S]

private theorem language_concat {p q : Language A} {w : Word A} :
    w.toList ∈ p*q ↔
      ∃ x y : Word A, x.toList ∈ p ∧ y.toList ∈ q ∧ x*y=w := by
  rw [Language.mem_mul]
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    exact ⟨FreeMonoid.ofList x,FreeMonoid.ofList y,hx,hy,FreeMonoid.toList.injective h⟩
  · rintro ⟨x,y,hx,hy,h⟩
    exact ⟨x.toList,hx,y.toList,hy,congrArg FreeMonoid.toList h⟩

private theorem concat_matches {p q : RegularExpression A} {w : Word A} :
    w.toList ∈ (p*q).matches' ↔
      ∃ x y : Word A, x.toList ∈ p.matches' ∧ y.toList ∈ q.matches' ∧ x*y=w := by
  rw [RegularExpression.matches'_mul,language_concat]

private theorem star_matches (b w : Word A) :
    w.toList ∈ (literal b.toList).star.matches' ↔ ∃ n, w=b^n := by
  exact (literal_star b w.toList).trans
    (exists_congr fun n => FreeMonoid.toList.injective.eq_iff)

private def frameRegex {c : ℕ} (f : Frame A c) : RegularExpression A :=
  literal f.1.val.toList * (literal f.2.1.val.toList).star * literal f.2.2.val.toList

private theorem frame_matches {c : ℕ} (f : Frame A c) (w : Word A) :
    w.toList ∈ (frameRegex f).matches' ↔ ∃ n, f.spell n=w := by
  unfold frameRegex
  rw [concat_matches]
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    obtain ⟨p,u,hp,hu,he⟩ := concat_matches.mp hx
    obtain ⟨n,hn⟩ := (star_matches _ _).mp hu
    rw [literal_matches] at hp hy
    have ha := FreeMonoid.toList.injective (Set.mem_singleton_iff.mp hp)
    have hb := FreeMonoid.toList.injective (Set.mem_singleton_iff.mp hy)
    exact ⟨n,by simpa only [←ha,←hb,←hn,Frame.spell,he] using h⟩
  · rintro ⟨n,rfl⟩
    refine ⟨f.1.val*f.2.1.val^n,f.2.2.val,?_,by rw [literal_matches]; rfl,rfl⟩
    exact concat_matches.mpr ⟨_,_,by rw [literal_matches]; rfl,
      (star_matches _ _).mpr ⟨n,rfl⟩,rfl⟩

private def alt : List (RegularExpression A) → RegularExpression A
  | [] => 0
  | r::rs => r + alt rs

private theorem alt_matches {xs : List (RegularExpression A)} {w : Word A} :
    w.toList ∈ (alt xs).matches' ↔ ∃ r ∈ xs, w.toList ∈ r.matches' := by
  induction xs with
  | nil =>
    simp [alt,Language.zero_def,Set.mem_empty_iff_false]
    change ¬ (w.toList ∈ (∅ : Set (List A)))
    exact id
  | cons p ps ih =>
    rw [alt,RegularExpression.matches'_add,Language.mem_add,ih]
    constructor
    · rintro (h | h)
      · exact ⟨p,List.mem_cons_self,h⟩
      · obtain ⟨r,hr,hm⟩ := h
        exact ⟨r,List.mem_cons_of_mem _ hr,hm⟩
    · rintro ⟨r,hr,hm⟩
      rcases List.mem_cons.mp hr with rfl | h
      · exact Or.inl hm
      · exact Or.inr ⟨r,h,hm⟩

private theorem union_frames {c : ℕ} (fs : List (Frame A c))
    (hall : ∀ f, f ∈ fs) (w : Word A) :
    w.toList ∈ (alt (fs.map frameRegex)).matches' ↔
      ∃ (f : Frame A c) (j : ℕ), f.spell j=w := by
  rw [alt_matches]
  constructor
  · rintro ⟨r,hr,hm⟩
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨j,hj⟩ := (frame_matches f w).mp hm
    exact ⟨f,j,hj⟩
  · rintro ⟨f,j,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨f,hall f,rfl⟩,(frame_matches f _).mpr ⟨j,rfl⟩⟩

private theorem union_short {c : ℕ} (xs : List (ShortWord A c))
    (hall : ∀ f, f ∈ xs) (w : Word A) :
    w.toList ∈ (alt (xs.map fun q => literal q.val.toList)).matches' ↔ w.length≤c := by
  rw [alt_matches]
  constructor
  · rintro ⟨r,hr,hm⟩
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    rw [literal_matches] at hm
    rw [FreeMonoid.toList.injective (Set.mem_singleton_iff.mp hm)]
    exact x.property
  · intro h
    let x : ShortWord A c := ⟨w,h⟩
    exact ⟨literal w.toList,List.mem_map.mpr ⟨x,hall x,rfl⟩,by rw [literal_matches]; rfl⟩

private theorem exact_slots {c : ℕ} (R : RegularExpression A)
    (hR : ∀ w : Word A, w.toList ∈ R.matches' ↔ ∃ (f : Frame A c) (j : ℕ), f.spell j=w)
    (k : ℕ) (w : Word A) :
    w.toList ∈ (R^k).matches' ↔
      ∃ (f : Fin k → Frame A c) (e : Fin k → ℕ),
        (List.ofFn fun i => (f i).spell (e i)).prod = w := by
  simp only [RegularExpression.matches'_pow]
  induction k generalizing w with
  | zero =>
    rw [pow_zero,Language.mem_one]
    constructor
    · intro h
      exact ⟨Fin.elim0,Fin.elim0,FreeMonoid.toList.injective h.symm⟩
    · rintro ⟨f,e,h⟩
      exact congrArg FreeMonoid.toList h.symm
  | succ k ih =>
    rw [pow_succ',language_concat]
    constructor
    · rintro ⟨x,y,hx,hy,h⟩
      obtain ⟨f,n,rfl⟩ := (hR x).mp hx
      obtain ⟨fs,es,rfl⟩ := (ih y).mp hy
      exact ⟨Fin.cases f fs,Fin.cases n es,by
        simpa only [List.ofFn_succ,List.prod_cons,Fin.cases_zero,Fin.cases_succ] using h⟩
    · rintro ⟨f,e,h⟩
      rw [List.ofFn_succ,List.prod_cons] at h
      exact ⟨_,_,(hR _).mpr ⟨f 0,e 0,rfl⟩,(ih _).mpr ⟨_,_,rfl⟩,h⟩

theorem one_power_regular [Finite A] (c k : ℕ) :
    ∃ R : RegularExpression A, ∀ w : Word A,
      w.toList ∈ R.matches' ↔ OnePowerShape c k w := by
  classical
  letI : Fintype (Frame A c) := Fintype.ofFinite _
  letI : Fintype (ShortWord A c) := Fintype.ofFinite _
  let fs : List (Frame A c) := Finset.univ.toList
  let ss : List (ShortWord A c) := Finset.univ.toList
  let R := alt (fs.map frameRegex)
  let tail := alt (ss.map fun (q : ShortWord A c) => literal q.val.toList)
  have hR := union_frames fs (by simp [fs])
  have ht := union_short ss (by simp [ss])
  refine ⟨R^k*tail,fun w => ?_⟩
  rw [concat_matches]
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    obtain ⟨f,e,rfl⟩ := (exact_slots R hR k x).mp hx
    exact ⟨(f,⟨y,(ht y).mp hy⟩),e,h⟩
  · rintro ⟨⟨f,r⟩,e,rfl⟩
    exact ⟨_,r.val,(exact_slots R hR k _).mpr ⟨f,e,rfl⟩,(ht r.val).mpr r.property,rfl⟩

theorem normalize_sharp_growth [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (s : PosWord A →ₙ* S) :
    let c := blockLength A S
    let k := Fintype.card A^c
    ∃ R : RegularExpression A,
      (∀ N, ({w : Word A | w.length≤N ∧ w.toList ∈ R.matches'}).ncard ≤
        Nat.card (Skeleton A c k)*(N+1)^k) ∧
      ∀ w : Word A, (normalize s w).toList ∈ R.matches' ∧ Preserves s w (normalize s w) := by
  let c := blockLength A S
  let k := Fintype.card A^c
  obtain ⟨R,hR⟩ := one_power_regular (A:=A) c k
  refine ⟨R,?_,fun w => ⟨(hR _).mpr (normalize_one_power s w),normalize_sound s w⟩⟩
  intro N
  have he : {w : Word A | w.length≤N ∧ w.toList ∈ R.matches'} =
      {w : Word A | w.length≤N ∧ OnePowerShape c k w} := by
    ext w
    simp only [Set.mem_setOf_eq,hR]
  rw [he]
  exact one_power_card c k N

end P13.Collect
