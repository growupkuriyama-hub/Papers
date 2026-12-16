import P13.Observation

/-! The algebraic return at repeated prefix records in the current
one-decomposition argument. The exact accepted/rejected suffix is used
throughout; cardinality equality of two marked sets is not enough. -/
namespace P13.OneHole
open P11.FixedTyping P13.Observation

/-- At equal prefix records, the unchanged return loop has an exposed
idempotent power. The marked loop supplies the lower idempotent. -/
theorem prefix_pair_exposes {T : Type*} [Semigroup T] [Fintype T]
    (C : Tests T) (P : Set T) (hP : P∈C)
    (p q : WithOne T) (y y' : T) (marked : Set (WithOne T))
    (fixed : p*(y : WithOne T)=p)
    (newMark : p*(y' : WithOne T)∈marked)
    (closed : ∀ w∈marked, w*(y : WithOne T)∈marked ∧ w*(y' : WithOne T)∈marked)
    (good : p*q∈(fun z : T => (z : WithOne T)) '' P)
    (bad : ∀ w∈marked, w*q∉(fun z : T => (z : WithOne T)) '' P) :
    ∃ (e : T) (k : ℕ), 0<k ∧ (e : WithOne T)=(y : WithOne T)^k ∧ Exposed C e := by
  let a : WithOne T := y
  let b : WithOne T := y'
  letI : Fintype (WithOne T) := inferInstanceAs (Fintype (Option T))
  obtain ⟨k,hk,he₀⟩ := exists_pos_idempotent_pow a
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have lift (x : T) (n : ℕ) : ∃ v : T, (v : WithOne T)=(x : WithOne T)^(n+1) := by
    induction n with
    | zero => exact ⟨x,by simp⟩
    | succ n ih =>
      obtain ⟨u,hu⟩ := ih
      exact ⟨u*x,by rw [pow_succ,←hu,WithOne.coe_mul]⟩
  obtain ⟨e,he⟩ := lift y j
  have heId : (e : WithOne T)*(e : WithOne T)=e := by rw [he]; exact he₀
  have fix_pow (n : ℕ) : p*a^n=p := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,←mul_assoc,ih,fixed]
  have close_pow (w : WithOne T) (hw : w∈marked) (n : ℕ) : w*a^n∈marked := by
    induction n with
    | zero => simpa using hw
    | succ n ih => rw [pow_succ,←mul_assoc]; exact (closed _ ih).1
  have hpe : p*(e : WithOne T)=p := by rw [he]; exact fix_pow _
  have hme (w : WithOne T) (hw : w∈marked) : w*(e : WithOne T)∈marked := by
    rw [he]
    exact close_pow w hw _
  let d := e*y'*e
  have hd : (d : WithOne T)=(e : WithOne T)*b*e := by simp only [d,b,WithOne.coe_mul]
  have hpd : p*(d : WithOne T)∈marked := by
    rw [hd,←mul_assoc,←mul_assoc,hpe]
    exact hme _ newMark
  have hmd (w : WithOne T) (hw : w∈marked) : w*(d : WithOne T)∈marked := by
    rw [hd,←mul_assoc,←mul_assoc]
    exact hme _ ((closed _ (hme _ hw)).2)
  obtain ⟨m,hm,hpow⟩ := exists_pos_idempotent_pow (d : WithOne T)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨f,hf⟩ := lift d r
  have hpf : p*(f : WithOne T)∈marked := by
    rw [hf]
    clear hm hpow hf
    induction r with
    | zero => simpa using hpd
    | succ r ih => rw [pow_succ,←mul_assoc]; exact hmd _ ih
  have heLeft : (e : WithOne T)*d=d := by rw [hd,←mul_assoc,←mul_assoc,heId]
  have heRight : (d : WithOne T)*e=d := by rw [hd,mul_assoc ((e : WithOne T)*b),heId]
  have lower (i : ℕ) : (e : WithOne T)*(d : WithOne T)^(i+1)=(d : WithOne T)^(i+1) ∧
      (d : WithOne T)^(i+1)*(e : WithOne T)=(d : WithOne T)^(i+1) := by
    induction i with
    | zero => simpa using And.intro heLeft heRight
    | succ i ih =>
      constructor
      · rw [pow_succ,←mul_assoc,ih.1]
      · rw [pow_succ,mul_assoc,heRight]
  have hfId : (f : WithOne T)*(f : WithOne T)=f := by rw [hf]; exact hpow
  have hef : (e : WithOne T)*f=f := by rw [hf]; exact (lower r).1
  have hfe : (f : WithOne T)*e=f := by rw [hf]; exact (lower r).2
  have hPass : passes P p q e := by simpa only [passes,hpe] using good
  have hFail : ¬passes P p q f := bad _ hpf
  have hNe : f≠e := fun hh => hFail (by rw [hh]; exact hPass)
  exact ⟨e,j+1,hk,he,WithOne.coe_inj.mp (by rw [WithOne.coe_mul]; exact heId),
    f,⟨WithOne.coe_inj.mp (by rw [WithOne.coe_mul]; exact hfId),hNe,
       WithOne.coe_inj.mp (by rw [WithOne.coe_mul]; exact hef),
       WithOne.coe_inj.mp (by rw [WithOne.coe_mul]; exact hfe)⟩,
    P,hP,p,q,hPass,hFail⟩

/-- A record distinguishes the unchanged product from the products
of all nonempty selections of independently shortened blocks. -/
inductive PairSelect {M : Type*} [Monoid M] :
    List (M × M) → M → Bool → Prop
  | nil : PairSelect [] 1 false
  | keep {x xs u b} : PairSelect xs u b → PairSelect (x::xs) (x.1*u) b
  | change {x xs u b} : PairSelect xs u b → PairSelect (x::xs) (x.2*u) true

namespace PairSelect

variable {M : Type*} [Monoid M]

theorem append {xs ys : List (M × M)} {x y : M} {b c : Bool}
    (hx : PairSelect xs x b) (hy : PairSelect ys y c) :
    PairSelect (xs++ys) (x*y) (b || c) := by
  induction hx with
  | nil => simpa using hy
  | keep hx ih => rw [List.cons_append,mul_assoc]; exact .keep ih
  | change hx ih => rw [List.cons_append,mul_assoc]; exact .change ih

def clean (xs : List (M × M)) : M := (xs.map Prod.fst).prod

def changed (xs : List (M × M)) : Set M := {x | PairSelect xs x true}

theorem clean_ok (xs : List (M × M)) : PairSelect xs (clean xs) false := by
  induction xs with
  | nil => exact .nil
  | cons a as ih => exact .keep ih

theorem all_changed_ok (a : M × M) (xs : List (M × M)) :
    PairSelect (a::xs) (((a::xs).map Prod.snd).prod) true := by
  induction xs generalizing a with
  | nil => exact .change .nil
  | cons b bs ih => exact .change (ih b)

end PairSelect

/-- The equality of the two complete finite records is sufficient.
The type of the literal segment between the cuts is the unchanged
block product; the suffix can be the original untouched remainder. -/
theorem equal_records_expose {T : Type*} [Semigroup T] [Fintype T]
    (C : Tests T) (P : Set T) (hP : P∈C)
    (xs : List (WithOne T × WithOne T)) (y : WithOne T × WithOne T)
    (ys : List (WithOne T × WithOne T)) (q : WithOne T)
    (p p' : T)
    (oldType : (p : WithOne T)=PairSelect.clean (y::ys))
    (newType : (p' : WithOne T)=((y::ys).map Prod.snd).prod)
    (sameClean : PairSelect.clean (xs++y::ys)=PairSelect.clean xs)
    (sameMarked : PairSelect.changed (xs++y::ys)=PairSelect.changed xs)
    (good : PairSelect.clean xs*q∈(fun z : T => (z : WithOne T)) '' P)
    (bad : ∀ w∈PairSelect.changed (xs++y::ys),
      w*q∉(fun z : T => (z : WithOne T)) '' P) :
    ∃ (e : T) (k : ℕ), 0<k ∧ (e : WithOne T)=(p : WithOne T)^k ∧ Exposed C e := by
  refine prefix_pair_exposes C P hP (PairSelect.clean xs) q p p' (PairSelect.changed xs) ?_ ?_ ?_ good ?_
  · rw [oldType]
    simpa only [PairSelect.clean,List.map_append,List.prod_append] using sameClean
  · rw [newType,←sameMarked]
    exact (PairSelect.clean_ok xs).append (PairSelect.all_changed_ok y ys)
  · intro w hw
    have ho := PairSelect.clean_ok (y::ys)
    have hn := PairSelect.all_changed_ok y ys
    have hh : PairSelect xs w true := hw
    rw [oldType,newType,←sameMarked]
    exact ⟨hh.append ho,hh.append hn⟩
  · intro w hw
    apply bad w
    rw [sameMarked]
    exact hw

end P13.OneHole
