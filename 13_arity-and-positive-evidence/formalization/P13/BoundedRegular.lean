import P13.BoundedCount
import Mathlib.Computability.RegularExpressions

/-! A regular-expression realization of the finite-base bounded
codomain. Both directions are checked; this is not merely a regular
superset of unknown growth. -/
namespace P13

open Scan

variable {A : Type*}

private def literal : List A → RegularExpression A
  | [] => 1
  | a::as => RegularExpression.char a * literal as

private theorem literal_matches (w : List A) :
    (literal w).matches' = ({w} : Language A) := by
  induction w with
  | nil => exact Language.one_def
  | cons a as ih =>
    ext x
    simp only [literal,RegularExpression.matches'_mul,RegularExpression.matches'_char,ih,
      Language.mem_mul,Set.mem_singleton_iff]
    constructor
    · rintro ⟨l,rfl,r,rfl,hr⟩
      exact hr.symm
    · rintro rfl
      exact ⟨[a],rfl,as,rfl,rfl⟩

private theorem singleton_pow_match (w : Word A) (n : ℕ) (x : List A) :
    x ∈ ({w.toList} : Language A)^n ↔ x=(w^n).toList := by
  induction n generalizing x with
  | zero => simp [Language.mem_one]
  | succ n ih =>
    rw [pow_succ',Language.mem_mul]
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      rw [Set.mem_singleton_iff.mp ha,(ih b).mp hb,pow_succ',FreeMonoid.toList_mul]
    · intro h
      refine ⟨w.toList,rfl,(w^n).toList,(ih _).mpr rfl,?_⟩
      simpa only [pow_succ',FreeMonoid.toList_mul] using h.symm

private theorem literal_star (b : Word A) (w : List A) :
    w ∈ (literal b.toList).star.matches' ↔ ∃ n, w=(b^n).toList := by
  rw [RegularExpression.matches'_star,literal_matches,Language.kstar_eq_iSup_pow,Language.mem_iSup]
  exact exists_congr (fun n => singleton_pow_match b n w)

private def unionStars : List (Word A) → RegularExpression A
  | [] => 0
  | b::bs => (literal b.toList).star + unionStars bs

private theorem union_star_match (bs : List (Word A)) (w : List A) :
    w ∈ (unionStars bs).matches' ↔ ∃ u ∈ bs, ∃ n : ℕ, w=(u^n).toList := by
  induction bs with
  | nil =>
    simp [unionStars,Language.zero_def,Set.mem_empty_iff_false]
    change ¬ (w ∈ (∅ : Set (List A)))
    exact id
  | cons b bs ih =>
    simp only [unionStars,RegularExpression.matches'_add,Language.mem_add,literal_star,ih,List.mem_cons]
    constructor
    · rintro (⟨n,hn⟩ | ⟨u,hu,n,hn⟩)
      · exact ⟨b,.inl rfl,n,hn⟩
      · exact ⟨u,.inr hu,n,hn⟩
    · rintro ⟨u,(rfl | hu),n,hn⟩
      · exact .inl ⟨n,hn⟩
      · exact .inr ⟨u,hu,n,hn⟩

private theorem union_power (bs : List (Word A)) (n : ℕ) (w : Word A) :
    w.toList ∈ ((unionStars bs).matches')^n ↔
      ∃ ps : List (Piece A), ps.length=n ∧ (∀ p ∈ ps, p.1 ∈ bs) ∧ product ps=w := by
  induction n generalizing w with
  | zero =>
    simp only [pow_zero,Language.mem_one]
    constructor
    · intro he
      exact ⟨[],rfl,by simp,FreeMonoid.toList.injective he.symm⟩
    · rintro ⟨ps,hl,_,he⟩
      rw [List.eq_nil_of_length_eq_zero hl] at he
      exact congrArg FreeMonoid.toList he.symm
  | succ n ih =>
    rw [pow_succ',Language.mem_mul]
    constructor
    · rintro ⟨l,hl,r,hr,he⟩
      obtain ⟨u,hu,k,rfl⟩ := (union_star_match bs l).mp hl
      obtain ⟨ps,hN,hF,hP⟩ := (ih (FreeMonoid.ofList r)).mp hr
      refine ⟨(u,k)::ps,by simp [hN],?_,?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hu
        · exact hF p hp
      · apply FreeMonoid.toList.injective
        change (u^k*product ps).toList=w.toList
        simpa only [FreeMonoid.toList_mul,hP,FreeMonoid.toList_ofList] using he
    · rintro ⟨ps,hN,hF,hP⟩
      cases ps with
      | nil => simp at hN
      | cons p ps =>
        have hTail : ps.length=n := by simpa using hN
        have hr := (ih (product ps)).mpr
          ⟨ps,hTail,fun q hq => hF q (List.mem_cons_of_mem _ hq),rfl⟩
        refine ⟨(p.1^p.2).toList,(union_star_match bs _).mpr
          ⟨p.1,hF p List.mem_cons_self,p.2,rfl⟩,(product ps).toList,hr,?_⟩
        exact congrArg FreeMonoid.toList hP

private theorem pad_pieces (ps : List (Piece A)) {n : ℕ} (h : ps.length≤n) :
    ∃ q : List (Piece A), q.length=n ∧
      (∀ p ∈ q, p ∈ ps ∨ p=(1,0)) ∧ product q=product ps := by
  let qs := List.replicate (n-ps.length) ((1 : Word A),0)
  have hh : ∀ k, product (List.replicate k ((1 : Word A),0)) = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      change (1 : Word A)^0*product (List.replicate k ((1 : Word A),0))=1
      simp [ih]
  refine ⟨ps++qs,by simp [qs]; omega,?_,?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hl | hr
    · exact .inl hl
    · exact .inr ((List.mem_replicate.mp hr).2)
  · change ((ps++qs).map _).prod=(ps.map _).prod
    rw [List.map_append,List.prod_append]
    have he : (qs.map (fun p : Piece A => p.1^p.2)).prod=1 := hh _
    rw [he,mul_one]

/-- The bounded shape is exactly described by a regular expression:
a fixed power of the union of stars over the finite set of bases. -/
theorem bounded_shape_is_regular [Finite A] (c n : ℕ) :
    ∃ E : RegularExpression A, ∀ w : Word A,
      w.toList ∈ E.matches' ↔ BoundedShape c n w := by
  classical
  letI : Fintype (ShortWord A c) := Fintype.ofFinite _
  let bs : List (Word A) := ((Finset.univ : Finset (ShortWord A c)).toList).map Subtype.val
  have all (u : Word A) : u ∈ bs ↔ u.length≤c := by
    change u ∈ List.map Subtype.val _ ↔ _
    constructor
    · intro h
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      exact v.property
    · intro h
      exact List.mem_map.mpr ⟨⟨u,h⟩,by simp,rfl⟩
  refine ⟨(unionStars bs)^n,fun w => ?_⟩
  rw [RegularExpression.matches'_pow,union_power]
  constructor
  · rintro ⟨q,hl,hq,he⟩
    exact ⟨q,hl.le,fun p hp => (all p.1).mp (hq p hp),he⟩
  · rintro ⟨ps,hl,hf,he⟩
    obtain ⟨q,hQ,hM,hV⟩ := pad_pieces ps hl
    refine ⟨q,hQ,?_,hV.trans he⟩
    intro p hp
    apply (all p.1).mpr
    rcases hM p hp with ho | rfl
    · exact hf _ ho
    · simp

/-- The existential and growth assertions of the uniform reduction.
The remaining program obligation is a polynomial-time procedure
that produces a representative in the displayed expression. -/
theorem uniform_reduction_existence {S : Type*} [Semigroup S]
    [Fintype A] [LinearOrder A] [Fintype S] (s : P11.FixedTyping.PosWord A →ₙ* S) :
    let c := blockLength A S
    let b := 9*Fintype.card A^c+1
    ∃ (E : RegularExpression A) (K : ℕ),
      (∀ n : ℕ, ({w : Word A | w.length≤n ∧ w.toList ∈ E.matches'}).ncard≤K*(n+1)^b) ∧
      ∀ x : Word A, ∃ y : Word A, y.toList ∈ E.matches' ∧
        x.length=y.length ∧ (∀ a, x.toList.count a=y.toList.count a) ∧
        P11.FixedTyping.extendTyping s x=P11.FixedTyping.extendTyping s y ∧
        ∀ L, SubTwo L s → P11.FixedTyping.WordDist L x y := by
  let c := blockLength A S
  let b := 9*Fintype.card A^c+1
  obtain ⟨E,hE⟩ := bounded_shape_is_regular (A:=A) c b
  obtain ⟨K,hK⟩ := bounded_shape_polynomial (A:=A) c b
  obtain ⟨cuts,ha,hnf⟩ := bounded_normal_forms s
  refine ⟨E,K,?_,?_⟩
  · intro n
    have he : {w : Word A | w.length≤n ∧ w.toList ∈ E.matches'} =
        {w : Word A | w.length≤n ∧ BoundedShape c b w} := by
      ext w
      simp only [Set.mem_setOf_eq,hE]
    rw [he]
    exact hK n
  · intro x
    obtain ⟨y,hy,hB⟩ := hnf x
    exact ⟨y,(hE y).mpr hB,hy.length,hy.counts,hy.typing s ha,fun _ hL => hy.distribution s ha hL⟩

end P13
