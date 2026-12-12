import P13.Arity
import P13.Observation

/-! Quantitative failure at one hole. This proves exponential growth
of the universal distinctions, not the separate grammar-size lower bound. -/
namespace P13.Observation

open P11.FixedTyping

variable {A S : Type*} [Semigroup S]

private def encode (u v : Word A) : List Bool → Word A
  | [] => 1
  | b::bs => (if b then v else u) * encode u v bs

private theorem encode_length (u v : Word A) (h : u.length=v.length) (w : List Bool) :
    (encode u v w).length=u.length*w.length := by
  induction w with
  | nil => simp [encode]
  | cons b bs ih =>
    cases b <;> simp only [encode,if_true,if_false,Bool.false_eq_true,
      FreeMonoid.length_mul,List.length_cons,ih,←h,Nat.mul_succ] <;> omega

private theorem encode_injective (u v : Word A) (hu : 0<u.length)
    (h : u.length=v.length) (hne : u≠v) : Function.Injective (encode u v) := by
  intro w
  induction w with
  | nil =>
    intro y he
    cases y with
    | nil => rfl
    | cons b bs =>
      have hh := congrArg FreeMonoid.length he
      rw [encode_length _ _ h,encode_length _ _ h] at hh
      exact (Nat.ne_of_gt (Nat.mul_pos hu (by simp : 0 < (b::bs).length))
        (by simpa using hh.symm)).elim
  | cons a w ih =>
    intro y he
    cases y with
    | nil =>
      have hh := congrArg FreeMonoid.length he
      rw [encode_length _ _ h,encode_length _ _ h] at hh
      exact (Nat.ne_of_gt (Nat.mul_pos hu (by simp : 0 < (a::w).length))
        (by simpa using hh)).elim
    | cons b y =>
      change (if a then v else u)*encode u v w=(if b then v else u)*encode u v y at he
      let wa := if a then v else u
      let wb := if b then v else u
      have hlen : wa.toList.length=wb.toList.length := by
        change wa.length=wb.length
        cases a <;> cases b <;> simp [wa,wb,h]
      have hp := congrArg (fun q : Word A => q.toList.take wa.toList.length) he
      change (wa.toList++(encode u v w).toList).take wa.toList.length=
        (wb.toList++(encode u v y).toList).take wa.toList.length at hp
      rw [List.take_append_of_le_length (Nat.le_refl _),
        List.take_append_of_le_length hlen.le,List.take_length,hlen,List.take_length] at hp
      have hab : (if a then v else u)=(if b then v else u) :=
        FreeMonoid.toList.injective hp
      have hab' : a=b := by
        cases a <;> cases b <;> try rfl
        · exact (hne hab).elim
        · exact (hne hab.symm).elim
      subst b
      exact congrArg (List.cons a) (ih (mul_left_cancel he))

private theorem encode_type (t : PosWord A →ₙ* S) (e : S)
    (u v : PosWord A) (he : e*e=e) (hu : t u=e) (hv : t v=e)
    (bs : List Bool) (hb : bs≠[]) :
    extendTyping t (encode u.val v.val bs) = (e : WithOne S) := by
  induction bs with
  | nil => contradiction
  | cons b rest ih =>
    have ht : extendTyping t (if b then v.val else u.val)=(e : WithOne S) := by
      cases b <;> simp [hu,hv]
    simp only [encode,map_mul,ht]
    cases rest with
    | nil => simp [encode]
    | cons x xs =>
      rw [ih (List.cons_ne_nil _ _),← WithOne.coe_mul,he]

/-- A failure supplies 2^n distinct literal words, all of one
exposed observation type and a fixed length times n. Each pair can
be distinguished in a one-hole target, by `one_hole_separates`. -/
theorem exponential_outside_safe {C : Tests S} (t : PosWord A →ₙ* S)
    (h : ¬RestrictedFibreCondition C t) :
    ∃ e, Exposed C e ∧ e ∉ safeIdeal C ∧ ∃ d : ℕ, 0<d ∧
      ∀ n : ℕ, 0<n →
        ∃ f : (Fin n → Bool) → PosWord A, Function.Injective f ∧
          ∀ a, (f a).val.length=d*n ∧ t (f a)=e := by
  classical
  unfold RestrictedFibreCondition CommFibre at h
  push_neg at h
  obtain ⟨e,he,x,y,hx,hy,hne⟩ := h
  let u := x*y
  let v := y*x
  have hl : u.val.length=v.val.length := by simp [u,v,FreeMonoid.length_mul,Nat.add_comm]
  have hu : 0<u.val.length := Nat.pos_of_ne_zero (fun h => u.property (FreeMonoid.length_eq_zero.mp h))
  have htu : t u=e := by rw [show u=x*y from rfl,map_mul,hx,hy,he.1]
  have htv : t v=e := by rw [show v=y*x from rfl,map_mul,hy,hx,he.1]
  refine ⟨e,he,fun hi => not_exposed_of_safe hi he,u.val.length,hu,?_⟩
  intro n hn
  let block (a : Fin n → Bool) : Word A := encode u.val v.val (List.ofFn a)
  have hlen (a : Fin n → Bool) : (block a).length=u.val.length*n := by
    simp only [block,encode_length _ _ hl,List.length_ofFn]
  let f (a : Fin n → Bool) : PosWord A := ⟨block a,by
    intro h0
    have hh := hlen a
    rw [h0,FreeMonoid.length_one] at hh
    exact (Nat.ne_of_gt (Nat.mul_pos hu hn)) hh.symm⟩
  refine ⟨f,?_,fun a => ⟨hlen a,?_⟩⟩
  · intro a b hab
    have he := encode_injective u.val v.val hu hl hne (congrArg Subtype.val hab)
    funext j
    have he' := congrArg (fun x : List Bool => x[j.val]?) he
    simpa only [List.getElem?_ofFn,j.isLt,dif_pos,Option.some.injEq] using he'
  · have ht : extendTyping t (f a).val=(e : WithOne S) := encode_type t e u v he.1 htu htv _ (by
      intro h0
      have hh := congrArg List.length h0
      simp only [List.length_ofFn,List.length_nil] at hh
      omega)
    rw [extendTyping_pos] at ht
    exact Option.some.inj ht

end P13.Observation
