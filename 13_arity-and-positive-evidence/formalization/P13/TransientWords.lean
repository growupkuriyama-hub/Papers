import P13.MinimalShortChange
import P13.IndependentClassGrowth
import P13.IndependentCompletionClassification
import P13.ObservationIdempotents
import Mathlib.Tactic.Ring

/-! Section 6.1 and the class count of Theorem 2.10(ii) in the edition
of 24 December 2026. The count runs over every word whose type lies
outside the minimal ideal, not only over words outside the larger safe
ideal of the earlier edition. -/
namespace P13.Transient
open P11.FixedTyping P13.Observation P13.OneHole P13.Collect

section Ideal
variable {S : Type*} [Semigroup S]

/-- Lemma "Cancellation in the minimal ideal". -/
theorem minimal_cancellation [Fintype S] (I : MinimalIdeal S) {x : S} (hx : x∈I.carrier)
    (u : WithOne S) :
    (∃ t : WithOne S, t*u*(x : WithOne S)=x) ∧
      ∀ y : WithOne S, u*(x : WithOne S)*y=u*x → (x : WithOne S)*y=x := by
  have first : ∃ t : WithOne S, t*u*(x : WithOne S)=x := by
    have hz : ∃ z : S, (z : WithOne S)=(x : WithOne S)*u*x := by
      rcases u with _ | v
      · exact ⟨x*x,by change _=(x : WithOne S)*1*x; rw [mul_one]; rfl⟩
      · exact ⟨x*v*x,rfl⟩
    obtain ⟨z,hz⟩ := hz
    obtain ⟨c,d,h⟩ := I.mem_principal z hx
    rw [hz] at h
    have step : (x : WithOne S)=(c*x*u)*x*d := by simpa only [mul_assoc] using h
    have iter (j : ℕ) : (x : WithOne S)=(c*x*u)^j*x*d^j := by
      induction j with
      | zero => simp only [pow_zero,one_mul,mul_one]
      | succ j ih =>
        calc
          (x : WithOne S)=(c*x*u)*x*d := step
          _ = (c*x*u)*((c*x*u)^j*x*d^j)*d := by rw [←ih]
          _ = (c*x*u)^(j+1)*x*d^(j+1) := by
            rw [pow_succ' (c*x*u) j,pow_succ d j]
            simp only [mul_assoc]
    -- Some positive power of c*x*u is idempotent.
    have pos : ∃ g : S, (g : WithOne S)=c*x*u := by
      rcases c with _ | b
      · rcases u with _ | v
        · exact ⟨x,by change _=(1 : WithOne S)*x*1; rw [one_mul,mul_one]⟩
        · exact ⟨x*v,by change _=(1 : WithOne S)*x*(v : WithOne S); rw [one_mul]; rfl⟩
      · rcases u with _ | v
        · exact ⟨b*x,by change _=(b : WithOne S)*x*1; rw [mul_one]; rfl⟩
        · exact ⟨b*x*v,rfl⟩
    obtain ⟨g,hg⟩ := pos
    let m := (Fintype.card S).factorial
    have hm : 0<m := Nat.factorial_pos _
    have hid : (g : WithOne S)^m*(g : WithOne S)^m=(g : WithOne S)^m := factorial_idempotent g
    have hfix : (g : WithOne S)^m*(x : WithOne S)=x := by
      have h := iter m
      rw [←hg] at h
      calc
        _ = (g : WithOne S)^m*((g : WithOne S)^m*x*d^m) := by rw [←h]
        _ = ((g : WithOne S)^m*(g : WithOne S)^m)*x*d^m := by simp only [mul_assoc]
        _ = x := by rw [hid,←h]
    refine ⟨(g : WithOne S)^(m-1)*c*x,?_⟩
    calc
      _ = (g : WithOne S)^(m-1)*(c*x*u)*x := by simp only [mul_assoc]
      _ = (g : WithOne S)^m*x := by rw [←hg,←pow_succ,Nat.sub_add_cancel hm]
      _ = x := hfix
  refine ⟨first,?_⟩
  intro y hy
  obtain ⟨t,ht⟩ := first
  calc
    (x : WithOne S)*y=t*u*x*y := by rw [ht]
    _ = t*(u*x*y) := by simp only [mul_assoc]
    _ = t*(u*x) := by rw [hy]
    _ = x := by rw [←mul_assoc,ht]

end Ideal

section Words
variable {A : Type*}

private theorem prefixes_eq {x y u v z : Word A} (hl : x.length=y.length)
    (hx : x*u=z) (hy : y*v=z) : x=y :=
  word_mul_inj hl (hx.trans hy.symm)

/-- If a positive power of u commutes with w, so does u. -/
theorem commute_of_power {u w : Word A} (hu : u≠1) (hw : w≠1) {m : ℕ}
    (hc : u^(m+1)*w=w*u^(m+1)) : u*w=w*u := by
  have hul : 0<u.length := Nat.pos_of_ne_zero (fun h => hu (FreeMonoid.length_eq_zero.mp h))
  have hwl : 0<w.length := Nat.pos_of_ne_zero (fun h => hw (FreeMonoid.length_eq_zero.mp h))
  have comm : Commute (u^(m+1)) w := hc
  have hc' : (u^w.length)^(m+1)*w=w*(u^w.length)^(m+1) := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    exact (comm.pow_left w.length).eq
  have hp : u^w.length=w^u.length := eq_pow_of_commuting_power hw
    (by rw [length_word_pow,Nat.mul_comm]) hc'
  obtain ⟨a,ha⟩ : ∃ a, w.length=a+1 := ⟨w.length-1,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, u.length=b+1 := ⟨u.length-1,by omega⟩
  let z := u^w.length
  have h1 : z=u*u^a := by dsimp only [z]; rw [ha,pow_succ']
  have h2 : z=w*w^b := by dsimp only [z]; rw [hp,hb,pow_succ']
  have h3 : u*z=z*u := by dsimp only [z]; rw [←pow_succ',←pow_succ]
  have h4 : w*z=z*w := by dsimp only [z]; rw [hp,←pow_succ',←pow_succ]
  -- Both products are prefixes of z*z.
  have hzl : u.length+w.length≤(z*z).length := by
    have hh : z.length=w.length*u.length := length_word_pow _ _
    have h5 : u.length≤z.length := by
      rw [hh]; simpa only [Nat.one_mul] using Nat.mul_le_mul_right u.length hwl
    have h6 : w.length≤z.length := by
      rw [hh]; simpa only [Nat.mul_one] using Nat.mul_le_mul_left w.length hul
    rw [FreeMonoid.length_mul]
    omega
  have e1 : (u*w)*(w^b*z)=(z*z)*u := by
    calc
      _ = u*(w*w^b)*z := by simp only [mul_assoc]
      _ = (u*z)*z := by rw [←h2]
      _ = z*(u*z) := by rw [←mul_assoc z u z,←h3]
      _ = _ := by rw [h3,mul_assoc]
  have e2 : (w*u)*(u^a*z)=(z*z)*w := by
    calc
      _ = w*(u*u^a)*z := by simp only [mul_assoc]
      _ = (w*z)*z := by rw [←h1]
      _ = z*(w*z) := by rw [←mul_assoc z w z,←h4]
      _ = _ := by rw [h4,mul_assoc]
  have p1 := congrArg (fun q : Word A => q.toList.take (u.length+w.length)) e1
  have p2 := congrArg (fun q : Word A => q.toList.take (u.length+w.length)) e2
  have takeLeft (x y : Word A) {n : ℕ} (h : n≤x.length) :
      (x*y).toList.take n=x.toList.take n := by
    change (x.toList++y.toList).take n=_
    exact List.take_append_of_le_length h
  simp only [takeLeft (z*z) _ hzl] at p1 p2
  rw [takeLeft (u*w) _ (by rw [FreeMonoid.length_mul])] at p1
  rw [takeLeft (w*u) _ (by rw [FreeMonoid.length_mul,Nat.add_comm])] at p2
  have full (x : Word A) {n : ℕ} (h : x.length≤n) : x.toList.take n=x.toList := List.take_of_length_le h
  rw [full (u*w) (by rw [FreeMonoid.length_mul])] at p1
  rw [full (w*u) (by rw [FreeMonoid.length_mul,Nat.add_comm])] at p2
  exact FreeMonoid.toList.injective (p1.trans p2.symm)

/-- Words commuting with a fixed positive word are powers of words no
longer than it. -/
theorem power_of_short {u w : Word A} (hw : w≠1) (h : u*w=w*u) :
    ∃ (r : Word A) (k : ℕ), r.length≤w.length ∧ u=r^k := by
  obtain ⟨r,i,j,hi,hj⟩ := commute_common_power u w h
  refine ⟨r,i,?_,hi⟩
  cases j with
  | zero => exact (hw (hj.trans (pow_zero r))).elim
  | succ j =>
    rw [hj,length_word_pow]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right r.length (Nat.succ_le_succ (Nat.zero_le j))

end Words

variable {A S : Type*} [Semigroup S]

private theorem type_positive (s : PosWord A →ₙ* S) (x : S) (w : Word A) :
    ∃ y : S, (y : WithOne S)=(x : WithOne S)*extendTyping s w := by
  by_cases h : w=1
  · exact ⟨x,by rw [h,map_one,mul_one]⟩
  · let v : PosWord A := ⟨w,h⟩
    exact ⟨x*s v,by rw [WithOne.coe_mul,←extendTyping_pos s v]⟩

/-- Read on from a prefix type x, collecting the return to the last
occurrence of each prefix type. -/
private theorem collect [Fintype S] [DecidableEq S] (I : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (hF : FibreCondition I s) (c : ℕ) (hc1 : 1≤c)
    (hc : ∀ e : S, e*e=e → e∉I.carrier → ∀ v : PosWord A, s v=e →
      ∃ w : PosWord A, s w=e ∧ w.val.length≤c) :
    ∀ (n : ℕ) (P : Finset S), P.card=n → ∀ (x : S) (w : List A), x∈P →
      (∀ u v : List A, w=u++v → ∀ y : S,
        (y : WithOne S)=(x : WithOne S)*extendTyping s (FreeMonoid.ofList u) → y∈P) →
      (∀ y : S, (y : WithOne S)=(x : WithOne S)*extendTyping s (FreeMonoid.ofList w) → y∉I.carrier) →
      BoundedShape c (2*n) (FreeMonoid.ofList w) := by
  classical
  intro n
  induction n with
  | zero =>
    intro P hP x w hx
    rw [Finset.card_eq_zero.mp hP] at hx
    exact (Finset.not_mem_empty x hx).elim
  | succ n ih =>
    intro P hP x w hx hvis hout
    -- The last return to x.
    let Ret (k : ℕ) := k≤w.length ∧
      (x : WithOne S)*extendTyping s (FreeMonoid.ofList (w.take k))=x
    have h0 : Ret 0 := ⟨Nat.zero_le _,by rw [List.take_zero,FreeMonoid.ofList_nil,map_one,mul_one]⟩
    let k := Nat.findGreatest Ret w.length
    have hk : Ret k := Nat.findGreatest_spec (P:=Ret) (Nat.zero_le _) h0
    have hlast (j : ℕ) (hj : k<j) : ¬Ret j := by
      intro h
      exact Nat.findGreatest_is_greatest hj h.1 h
    let u := w.take k
    let v := w.drop k
    have huv : w=u++v := (List.take_append_drop k w).symm
    have hu : ∃ (r : Word A) (i : ℕ), r.length≤c ∧ FreeMonoid.ofList u=r^i := by
      by_cases hu1 : FreeMonoid.ofList u=1
      · exact ⟨1,0,by rw [FreeMonoid.length_one]; exact Nat.zero_le _,by rw [hu1,pow_zero]⟩
      · let U : PosWord A := ⟨FreeMonoid.ofList u,hu1⟩
        have hret : x*s U=x := by
          apply WithOne.coe_inj.mp
          rw [WithOne.coe_mul,←extendTyping_pos s U]
          exact hk.2
        obtain ⟨m,hm⟩ := exists_idempotent_powSucc s U
        have hret' := powSucc_return s hret m
        have ht : s (PosWord.powSucc U m)∉I.carrier := by
          intro hi
          have hxI : x∈I.carrier := by rw [←hret']; exact I.mul_mem_left hi
          obtain ⟨y,hy⟩ := type_positive s x (FreeMonoid.ofList w)
          apply hout y hy
          by_cases hw1 : FreeMonoid.ofList w=1
          · rw [hw1,map_one,mul_one] at hy
            rw [WithOne.coe_inj.mp hy]; exact hxI
          · let W : PosWord A := ⟨FreeMonoid.ofList w,hw1⟩
            have hy' : y=x*s W := by
              apply WithOne.coe_inj.mp
              rw [WithOne.coe_mul,←extendTyping_pos s W]
              exact hy
            rw [hy']; exact I.mul_mem_right hxI
        obtain ⟨z,hz,hzl⟩ := hc _ hm ht _ rfl
        have hcomm := hF _ hm ht (PosWord.powSucc U m) z rfl hz
        rw [PosWord.val_powSucc] at hcomm
        have hcu := commute_of_power U.property z.property hcomm
        obtain ⟨r,i,hr,hi⟩ := power_of_short z.property hcu
        exact ⟨r,i,hr.trans hzl,hi⟩
    obtain ⟨r,i,hr,hi⟩ := hu
    cases hv : v with
    | nil =>
      refine ⟨[(r,i)],?_,?_,?_⟩
      · change 1≤2*(n+1); omega
      · intro p hp; rw [List.mem_singleton.mp hp]; exact hr
      · have hw : w=u := by rw [hv,List.append_nil] at huv; exact huv
        rw [hw,hi]
        simp [Scan.product]
    | cons a v' =>
      have hsplit : w=u++([a]++v') := by rw [huv,hv]; rfl
      let y := x*s ⟨FreeMonoid.of a,FreeMonoid.of_ne_one a⟩
      have hxu : (x : WithOne S)*extendTyping s (FreeMonoid.ofList u)=x := hk.2
      have hya : (y : WithOne S)=(x : WithOne S)*extendTyping s (FreeMonoid.ofList [a]) := by
        rw [WithOne.coe_mul,←extendTyping_pos s]
        rfl
      have hstep (t : List A) :
          (y : WithOne S)*extendTyping s (FreeMonoid.ofList t)=
            (x : WithOne S)*extendTyping s (FreeMonoid.ofList (u++([a]++t))) := by
        rw [FreeMonoid.ofList_append,FreeMonoid.ofList_append,map_mul,map_mul,hya,←mul_assoc,hxu,mul_assoc]
      have hulen : u.length=k := by
        dsimp only [u]; rw [List.length_take]; exact Nat.min_eq_left hk.1
      have hne (t q : List A) (ht : v'=t++q) (g : S)
          (hg : (g : WithOne S)=(y : WithOne S)*extendTyping s (FreeMonoid.ofList t)) : g≠x := by
        intro h
        apply hlast (k+1+t.length) (by omega)
        have hw : w=(u++([a]++t))++q := by rw [hsplit,ht]; simp only [List.append_assoc]
        have hl : (u++([a]++t)).length=k+1+t.length := by
          simp only [List.length_append,List.length_singleton,hulen]; omega
        refine ⟨?_,?_⟩
        · rw [hw,List.length_append,hl]; exact Nat.le_add_right _ _
        · have ht' : w.take (k+1+t.length)=u++([a]++t) := by rw [←hl,hw,List.take_left]
          rw [ht',←hstep,←hg,h]
      have hyP : ∀ t q : List A, v'=t++q → ∀ g : S,
          (g : WithOne S)=(y : WithOne S)*extendTyping s (FreeMonoid.ofList t) → g∈P.erase x := by
        intro t q ht g hg
        refine Finset.mem_erase.mpr ⟨hne t q ht g hg,?_⟩
        apply hvis (u++([a]++t)) q (by rw [hsplit,ht]; simp only [List.append_assoc])
        rw [hg,hstep]
      have hrest := ih (P.erase x) (by rw [Finset.card_erase_of_mem hx,hP]; rfl) y v'
        (hyP [] v' rfl y (by change _=_*extendTyping s 1; rw [map_one,mul_one])) hyP
        (by
          intro g hg
          apply hout g
          rw [hg,hstep,←hsplit])
      obtain ⟨ps,hlen,hps,hprod⟩ := hrest
      refine ⟨(r,i)::(FreeMonoid.of a,1)::ps,?_,?_,?_⟩
      · simp only [List.length_cons]; omega
      · intro p hp
        rcases List.mem_cons.mp hp with h|h
        · rw [h]; exact hr
        · rcases List.mem_cons.mp h with h|h
          · rw [h]; change (FreeMonoid.of a).length≤c
            rw [FreeMonoid.length_of]; exact hc1
          · exact hps p h
      · have he : Scan.product ((r,i)::(FreeMonoid.of a,1)::ps)=
            r^i*(FreeMonoid.of a*Scan.product ps) := by
          simp [Scan.product]
        change Scan.product _=_
        rw [he,←hi]
        have hp : Scan.product ps=FreeMonoid.ofList v' := hprod
        rw [hp,hsplit,FreeMonoid.ofList_append,FreeMonoid.ofList_append]
        rfl

/-- Lemma "Words of transient type"(a): one fixed bounded regular
language contains every word of transient type. -/
theorem transient_words_bounded [Fintype S] [Finite A] (I : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (hF : FibreCondition I s) :
    ∃ (c b : ℕ) (E : RegularExpression A),
      (∀ w : Word A, w.toList∈E.matches' ↔ BoundedShape c b w) ∧
      ∀ w : PosWord A, s w∉I.carrier → w.val.toList∈E.matches' := by
  classical
  let base (e : S) : ℕ := if h : ∃ w : PosWord A, s w=e then (Classical.choose h).val.length else 0
  let c := 1+Finset.univ.sup base
  have hc (e : S) (_ : e*e=e) (_ : e∉I.carrier) (v : PosWord A) (hv : s v=e) :
      ∃ w : PosWord A, s w=e ∧ w.val.length≤c := by
    have h : ∃ w : PosWord A, s w=e := ⟨v,hv⟩
    refine ⟨Classical.choose h,Classical.choose_spec h,?_⟩
    have hb : base e≤Finset.univ.sup base := Finset.le_sup (Finset.mem_univ e)
    have he : base e=(Classical.choose h).val.length := dif_pos h
    omega
  let b := 1+2*Fintype.card S
  obtain ⟨E,hE⟩ := bounded_shape_is_regular (A:=A) c b
  refine ⟨c,b,E,hE,?_⟩
  intro w hw
  apply (hE w.val).mpr
  cases hl : w.val.toList with
  | nil => exact (w.property (congrArg FreeMonoid.ofList hl)).elim
  | cons a t =>
    have hform : w.val=FreeMonoid.of a*FreeMonoid.ofList t := by
      have h := congrArg FreeMonoid.ofList hl
      exact h
    let x := s ⟨FreeMonoid.of a,FreeMonoid.of_ne_one a⟩
    have hx : (x : WithOne S)=extendTyping s (FreeMonoid.of a) := (extendTyping_pos s _).symm
    obtain ⟨ps,hlen,hps,hprod⟩ := collect I s hF c (Nat.le_add_right _ _) hc _ Finset.univ rfl x t
      (Finset.mem_univ _) (fun _ _ _ _ _ => Finset.mem_univ _) (by
        intro y hy
        have he : y=s w := by
          apply WithOne.coe_inj.mp
          rw [hy,hx,←map_mul,←hform,extendTyping_pos]
        rw [he]; exact hw)
    refine ⟨(FreeMonoid.of a,1)::ps,?_,?_,?_⟩
    · rw [List.length_cons]
      change ps.length+1≤1+2*Fintype.card S
      have hu : (Finset.univ : Finset S).card=Fintype.card S := rfl
      omega
    · intro p hp
      rcases List.mem_cons.mp hp with h|h
      · rw [h]; change (FreeMonoid.of a).length≤c
        rw [FreeMonoid.length_of]; exact Nat.le_add_right _ _
      · exact hps p h
    · have hp : Scan.product ps=FreeMonoid.ofList t := hprod
      change Scan.product ((FreeMonoid.of a,1)::ps)=w.val
      rw [hform,←hp]
      simp [Scan.product]

/-- The set whose cardinality is D_{h,s}(n) in Theorem 2.10(ii). -/
def transientClasses (I : MinimalIdeal S) (h : ℕ) (s : PosWord A →ₙ* S) (n : ℕ) : Set (Set (Word A)) :=
  (fun x => {y | ClassEquiv h s s y x}) '' {w : Word A | w.length≤n ∧ ∃ v : PosWord A, v.val=w ∧ s v∉I.carrier}

theorem restricted_subset_transient [Finite S] (I : MinimalIdeal S) (h : ℕ) (s : PosWord A →ₙ* S) (n : ℕ) :
    restrictedClasses h s s Set.univ n⊆transientClasses I h s n := by
  rintro _ ⟨w,⟨hn,hw⟩,rfl⟩
  refine ⟨w,⟨hn,⟨w,outsideType_pos hw⟩,rfl,?_⟩,rfl⟩
  intro hi
  exact (outsideType_iff (C:=(Set.univ : Tests S)) ⟨w,outsideType_pos hw⟩).mp hw
    (minimal_subset_safe I _ hi)

theorem transient_finite [Finite A] (I : MinimalIdeal S) (h : ℕ) (s : PosWord A →ₙ* S) (n : ℕ) :
    (transientClasses I h s n).Finite :=
  ((Set.toFinite (Set.univ : Set (ShortWord A n))).image Subtype.val |>.subset
    (fun w hw => ⟨⟨w,hw.1⟩,Set.mem_univ _,rfl⟩)).image _

/-- Theorem 2.10, (i) iff (ii), for the printed count. -/
theorem transient_classes_poly_iff [DecidableEq A] [DecidableEq S] [Fintype A] [Fintype S]
    (I : MinimalIdeal S) (s : PosWord A →ₙ* S) (onto : Function.Surjective s) {h : ℕ} (hh : 0<h) :
    (∃ B d : ℕ, ∀ n, (transientClasses I h s n).ncard≤B*(n+1)^d) ↔ 2≤h ∨ FibreCondition I s := by
  classical
  constructor
  · rintro ⟨B,d,hp⟩
    have hr : PolynomialClasses h s s Set.univ := ⟨B,d,fun n =>
      (Set.ncard_le_ncard (restricted_subset_transient I h s n) (transient_finite I h s n)).trans (hp n)⟩
    exact ((restricted_classes_poly_iff s s Set.univ onto hh).mp hr).imp id (all_tests_iff_paper11 I s).mp
  · intro hOK
    by_cases h₂ : 2≤h
    · let c := blockLength A (S×S)
      let d := Fintype.card A^c
      obtain ⟨R,hR,hRep⟩ := normalize_sharp_growth (joint s s)
      refine ⟨Nat.card (Skeleton A c d),d,?_⟩
      intro n
      let K := {w : Word A | w.length≤n ∧ w.toList∈R.matches'}
      have hFin : K.Finite := (Set.toFinite (Set.univ : Set (ShortWord A n)) |>.image Subtype.val).subset
        (fun w hw => ⟨⟨w,hw.1⟩,Set.mem_univ _,rfl⟩)
      have hs : transientClasses I h s n⊆(fun x => {y | ClassEquiv h s s y x}) '' K := by
        rintro _ ⟨w,⟨hn,_⟩,rfl⟩
        have he := normalize_joint_equiv s s h₂ w
        exact ⟨normalize (joint s s) w,⟨he.1 ▸ hn,(hRep w).1⟩,(class_eq he).symm⟩
      exact (Set.ncard_le_ncard hs (hFin.image _)).trans ((Set.ncard_image_le hFin).trans (hR n))
    · have hF : FibreCondition I s := hOK.resolve_left h₂
      obtain ⟨c,b,E,hE,hw⟩ := transient_words_bounded I s hF
      obtain ⟨B,hB⟩ := bounded_shape_polynomial (A:=A) c b
      refine ⟨B,b,?_⟩
      intro n
      let K := {w : Word A | w.length≤n ∧ BoundedShape c b w}
      have hFin : K.Finite := (Set.toFinite (Set.univ : Set (ShortWord A n)) |>.image Subtype.val).subset
        (fun w hw => ⟨⟨w,hw.1⟩,Set.mem_univ _,rfl⟩)
      have hs : transientClasses I h s n⊆(fun x => {y | ClassEquiv h s s y x}) '' K := by
        rintro _ ⟨w,⟨hn,v,rfl,hv⟩,rfl⟩
        exact ⟨v.val,⟨hn,(hE _).mp (hw v hv)⟩,rfl⟩
      exact (Set.ncard_le_ncard hs (hFin.image _)).trans ((Set.ncard_image_le hFin).trans (hB n))

/-- At one hole the classes are singletons and failure gives exponential growth. -/
theorem transient_classes_one_exp [Finite A] [Finite S] (I : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (hF : ¬FibreCondition I s) :
    ∃ d>0, ∀ n>0, 2^n≤(transientClasses I 1 s (d*n)).ncard := by
  obtain ⟨d,hd,h⟩ := restricted_classes_one_exp s s Set.univ
    (fun h => hF ((all_tests_iff_paper11 I s).mp h))
  exact ⟨d,hd,fun n hn => (h n hn).trans
    (Set.ncard_le_ncard (restricted_subset_transient I 1 s _) (transient_finite I 1 s _))⟩

/-- The tests in Theorem 2.10(iii)--(iv) are single types. They define
the same boundary as arbitrary tests. -/
def singleTypes (S : Type*) : Tests S := Set.range fun e : S => ({e} : Set S)

theorem single_types_iff [Finite S] (I : MinimalIdeal S) (s : PosWord A →ₙ* S) :
    RestrictedFibreCondition (singleTypes S) s ↔ FibreCondition I s := by
  constructor
  · intro h e he ht
    obtain ⟨k,_,hk⟩ := I.exists_proper_idempotent he ht
    exact h e ⟨he,k,hk,{e},⟨e,rfl⟩,1,1,passes_empty.mpr (Set.mem_singleton _),
      fun hh => hk.2.1 (Set.mem_singleton_iff.mp (passes_empty.mp hh))⟩
  · intro h
    exact smaller_family (Set.subset_univ _) ((all_tests_iff_paper11 I s).mpr h)

/-- Theorem 2.10 for the substitution typing, in the printed form. -/
theorem short_completions [Fintype A] [Fintype S] [DecidableEq A] [DecidableEq S]
    (I : MinimalIdeal S) (s : PosWord A →ₙ* S) (onto : Function.Surjective s) {f h : ℕ}
    (hf : 0<f) (hfh : f≤h) :
    let boundary := 2≤h ∨ FibreCondition I s
    (boundary ↔ ∃ B d : ℕ, ∀ n, (transientClasses I h s n).ncard≤B*(n+1)^d) ∧
    (boundary ↔ Completion.PolynomialCompletion s s (singleTypes S) f h) ∧
    (boundary ↔ Completion.PolynomialSingleSlot s s (singleTypes S) f h) := by
  have h1 := transient_classes_poly_iff I s onto (hf.trans_le hfh)
  have h2 := Completion.independent_observation_classification s s (singleTypes S) onto hf hfh
  simp only [single_types_iff I s] at h2
  exact ⟨h1.symm,h2.2.1,h2.2.2⟩

section Letters

/-- The typing determined by the images of the letters. -/
noncomputable def ofLetters (f : A → S) : PosWord A →ₙ* S where
  toFun w := (((FreeMonoid.lift fun a => (f a : WithOne S)) w.val : Option S)).get (by
    have h : ∀ (l : List A), l≠[] →
        ∃ y : S, (FreeMonoid.lift fun a => (f a : WithOne S)) (FreeMonoid.ofList l)=(y : WithOne S) := by
      intro l
      induction l with
      | nil => exact fun h => (h rfl).elim
      | cons a l ih =>
        intro _
        by_cases hl : l=[]
        · exact ⟨f a,by subst hl; simp [FreeMonoid.lift_apply]⟩
        · obtain ⟨y,hy⟩ := ih hl
          refine ⟨f a*y,?_⟩
          rw [FreeMonoid.ofList_cons,map_mul,hy,FreeMonoid.lift_eval_of]
          rfl
    obtain ⟨y,hy⟩ := h w.val.toList (fun h => w.property (congrArg FreeMonoid.ofList h))
    rw [FreeMonoid.ofList_toList] at hy
    rw [hy]
    rfl)
  map_mul' x y := by
    apply WithOne.coe_inj.mp
    rw [WithOne.coe_mul]
    have back (q : Option S) (hq : q.isSome) : ((q.get hq : S) : WithOne S)=q := Option.some_get hq
    erw [back,back,back]
    exact map_mul _ x.val y.val

theorem coe_ofLetters (f : A → S) (w : PosWord A) :
    ((ofLetters f w : S) : WithOne S)=(FreeMonoid.lift fun a => (f a : WithOne S)) w.val :=
  Option.some_get _

theorem ofLetters_of (f : A → S) (a : A) :
    ofLetters f ⟨FreeMonoid.of a,FreeMonoid.of_ne_one a⟩=f a := by
  apply WithOne.coe_inj.mp
  rw [coe_ofLetters]
  exact FreeMonoid.lift_eval_of _ _

/-- Corollary "All letter assignments": the one-hole condition holds
for every onto typing over every finite alphabet exactly when the
semigroup is a local group. -/
theorem all_letters_iff_local_group {S : Type} [Semigroup S] [Finite S] (I : MinimalIdeal S) :
    (∀ (A : Type) [Finite A] (s : PosWord A →ₙ* S), Function.Surjective s → FibreCondition I s) ↔
      LocalGroup S := by
  constructor
  · intro h e he
    apply (I.allUnits_corner_iff he).mpr
    by_contra ht
    let g : S⊕Unit → S := fun x => Sum.elim id (fun _ => e) x
    have onto : Function.Surjective (ofLetters g) := fun y => ⟨_,ofLetters_of g (.inl y)⟩
    have hc := h (S⊕Unit) (ofLetters g) onto e he ht
      ⟨FreeMonoid.of (.inl e),FreeMonoid.of_ne_one _⟩ ⟨FreeMonoid.of (.inr ()),FreeMonoid.of_ne_one _⟩
      (ofLetters_of g _) (ofLetters_of g _)
    have hl := congrArg FreeMonoid.toList hc
    have h' : ([.inl e,.inr ()] : List (S⊕Unit))=[.inr (),.inl e] := hl
    exact Sum.inl_ne_inr (List.cons.inj h').1
  · intro h A _ s _
    exact h.fibreCondition I s

end Letters
end P13.Transient
