import P11.LocalCorner

/-! Finite Green stability, the algebraic buffer needed to move from
one `J` class to ordered cuts with an `H`-class colour. The proofs
use idempotent powers, not a classification of finite semigroups. -/
namespace P13.OneHole.ForestGreen

variable {M : Type*} [Monoid M]

def LeRight (a b : M) : Prop := ∃ x,a=b*x
def LeLeft (a b : M) : Prop := ∃ x,a=x*b
def LeJ (a b : M) : Prop := ∃ x y,a=x*b*y

def SameRight (a b : M) : Prop := LeRight a b ∧ LeRight b a
def SameLeft (a b : M) : Prop := LeLeft a b ∧ LeLeft b a
def SameJ (a b : M) : Prop := LeJ a b ∧ LeJ b a
def SameH (a b : M) : Prop := SameRight a b ∧ SameLeft a b

theorem right_trans {a b c : M} (h : LeRight a b) (h' : LeRight b c) : LeRight a c := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := h'
  exact ⟨y*x,(mul_assoc _ _ _)⟩

theorem left_trans {a b c : M} (h : LeLeft a b) (h' : LeLeft b c) : LeLeft a c := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := h'
  exact ⟨x*y,(mul_assoc _ _ _).symm⟩

theorem green_trans {a b c : M} (h : LeJ a b) (h' : LeJ b c) : LeJ a c := by
  obtain ⟨x,y,rfl⟩ := h
  obtain ⟨u,v,rfl⟩ := h'
  exact ⟨x*u,v*y,by simp [mul_assoc]⟩

theorem right_leJ {a b : M} (h : LeRight a b) : LeJ a b := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨1,x,by simp⟩

theorem left_leJ {a b : M} (h : LeLeft a b) : LeJ a b := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨x,1,by simp⟩

theorem sandwich_powers {x y a : M} (h : a=x*a*y) (n : ℕ) :
    x^n*a*y^n=a := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      x^(n+1)*a*y^(n+1) = x*(x^n*a*y^n)*y := by
        rw [pow_succ' x,pow_succ y]
        simp only [mul_assoc]
      _ = a := by rw [ih,←h]

variable [Finite M]

theorem stable_right {a b : M} (h : LeJ a (a*b)) : SameRight a (a*b) := by
  obtain ⟨x,y,h⟩ := h
  let z := b*y
  have he : a=x*a*z := by simpa only [z,mul_assoc] using h
  obtain ⟨n,hn,hId⟩ := P11.FixedTyping.exists_pos_idempotent_pow x
  have hf := sandwich_powers he n
  have hx : x^n*a=a := calc
    x^n*a = x^n*(x^n*a*z^n) := by rw [hf]
    _ = (x^n*x^n)*a*z^n := by simp only [mul_assoc]
    _ = a := by rw [hId,hf]
  refine ⟨⟨y*z^(n-1),?_⟩,⟨b,rfl⟩⟩
  calc
    a = a*z^n := by
      rw [hx] at hf
      exact hf.symm
    _ = (a*b)*(y*z^(n-1)) := by
      rw [show z^n=z*z^(n-1) by rw [←pow_succ',show n-1+1=n by omega]]
      simp only [z,mul_assoc]

theorem stable_left {a b : M} (h : LeJ a (b*a)) : SameLeft a (b*a) := by
  obtain ⟨x,y,h⟩ := h
  let z := x*b
  have he : a=z*a*y := by simpa only [z,mul_assoc] using h
  obtain ⟨n,hn,hId⟩ := P11.FixedTyping.exists_pos_idempotent_pow y
  have hf := sandwich_powers he n
  have hx : a*y^n=a := calc
    a*y^n = (z^n*a*y^n)*y^n := by rw [hf]
    _ = z^n*a*(y^n*y^n) := mul_assoc _ _ _
    _ = a := by rw [hId,hf]
  refine ⟨⟨z^(n-1)*x,?_⟩,⟨b,rfl⟩⟩
  calc
    a = z^n*a := by
      rw [mul_assoc,hx] at hf
      exact hf.symm
    _ = (z^(n-1)*x)*(b*a) := by
      rw [show z^n=z^(n-1)*z by rw [←pow_succ,show n-1+1=n by omega]]
      simp only [z,mul_assoc]

theorem right_stable_cut {a b : M} (h : LeRight a b) (hJ : LeJ b a) : SameRight a b := by
  obtain ⟨x,rfl⟩ := h
  exact (stable_right hJ).symm

theorem left_stable_cut {a b : M} (h : LeLeft a b) (hJ : LeJ b a) : SameLeft a b := by
  obtain ⟨x,rfl⟩ := h
  exact (stable_left hJ).symm

/-- A consecutive product in the same J-class as both endpoints
has the right class of its first factor and the left class of its last. -/
theorem homogeneous_cut {a u b : M} (ha : LeJ a (a*u*b)) (hb : LeJ b (a*u*b)) :
    SameRight (a*u*b) a ∧ SameLeft (a*u*b) b := by
  exact ⟨right_stable_cut ⟨u*b,(mul_assoc _ _ _)⟩ ha,
    left_stable_cut ⟨a*u,rfl⟩ hb⟩

omit [Finite M] in
theorem sameRight_trans {a b c : M} (h : SameRight a b) (k : SameRight b c) : SameRight a c :=
  ⟨right_trans h.1 k.1,right_trans k.2 h.2⟩

omit [Finite M] in
theorem sameLeft_trans {a b c : M} (h : SameLeft a b) (k : SameLeft b c) : SameLeft a c :=
  ⟨left_trans h.1 k.1,left_trans k.2 h.2⟩

omit [Finite M] in
theorem sameH_trans {a b c : M} (h : SameH a b) (k : SameH b c) : SameH a c :=
  ⟨sameRight_trans h.1 k.1,sameLeft_trans h.2 k.2⟩

omit [Finite M] in
theorem sameH_symm {a b : M} (h : SameH a b) : SameH b a :=
  ⟨h.1.symm,h.2.symm⟩

theorem sameH_positive_power {a : M} (h : LeRight a (a*a)) (n : ℕ) :
    SameH (a^(n+1)) a := by
  obtain ⟨r,hr⟩ := h
  have hrPow : SameRight (a^(n+1)) a := by
    induction n with
    | zero =>
      simpa only [Nat.zero_add,pow_one] using (show SameRight a a from ⟨⟨1,(mul_one _).symm⟩,⟨1,(mul_one _).symm⟩⟩)
    | succ n ih =>
      apply sameRight_trans _ ih
      refine ⟨⟨a,pow_succ _ _⟩,⟨r,?_⟩⟩
      calc
        a^(n+1) = a^n*a := pow_succ _ _
        _ = a^n*(a*a*r) := congrArg (a^n*·) hr
        _ = (a^(n+1+1))*r := by rw [pow_succ a (n+1),pow_succ a n]; simp only [mul_assoc]
  exact ⟨hrPow,left_stable_cut ⟨a^n,pow_succ _ _⟩ (right_leJ hrPow.2)⟩

/-- A homogeneous H-class containing a product of two members
contains an idempotent. This does not assume a completely simple
ambient semigroup. -/
theorem sameH_has_idempotent {a b : M} (hab : SameH a b) (hprod : SameH (a*b) a) :
    ∃ e : M,e*e=e ∧ SameH e a := by
  obtain ⟨r,hr⟩ := hab.1.2
  have hR : LeRight a (a*a) := by
    exact right_trans hprod.1.2 ⟨r,by rw [hr]; simp only [mul_assoc]⟩
  obtain ⟨n,hn,hi⟩ := P11.FixedTyping.exists_pos_idempotent_pow a
  refine ⟨a^n,hi,?_⟩
  have he : n-1+1=n := by omega
  simpa only [he] using sameH_positive_power hR (n-1)

omit [Finite M] in
theorem sameH_idem_actions {e x : M} (h : e*e=e) (hx : SameH x e) :
    e*x=x ∧ x*e=x := by
  constructor
  · obtain ⟨r,hr⟩ := hx.1.1
    rw [hr,←mul_assoc,h]
  · obtain ⟨l,hl⟩ := hx.2.1
    rw [hl,mul_assoc,h]

omit [Finite M] in
theorem sameH_cancel_left {e a x y : M} (h : e*e=e)
    (ha : SameH a e) (hx : SameH x e) (hy : SameH y e)
    (he : a*x=a*y) : x=y := by
  obtain ⟨l,hl⟩ := ha.2.2
  have ht := congrArg (l*·) he
  simpa only [←mul_assoc,←hl,(sameH_idem_actions h hx).1,(sameH_idem_actions h hy).1] using ht

/-- Every combination of a left and a right class in one J-class
is represented. Used to charge cut colours to disjoint H-classes. -/
theorem exists_cut_class {a b : M} (h : SameJ a b) :
    ∃ c, SameLeft c a ∧ SameRight c b := by
  obtain ⟨x,y,hxy⟩ := h.1
  let c := b*y
  have hL : LeLeft a c := ⟨x,by simpa only [c,mul_assoc] using hxy⟩
  have hR : LeRight c b := ⟨y,rfl⟩
  exact ⟨c,(left_stable_cut hL (green_trans (right_leJ hR) h.2)).symm,
    right_stable_cut hR (green_trans h.2 (left_leJ hL))⟩

end P13.OneHole.ForestGreen
