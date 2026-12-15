import KuriyamaMathlib.Foundation.PositiveTyping

/-! Paper 13 uses positive components and positive internal gaps.
A two-hole promise imposes no one-hole comparison unless stated. -/
namespace KuriyamaMathlib.TypedWords

open KuriyamaMathlib.Foundation.FixedTyping

abbrev Word (A : Type*) := FreeMonoid A
abbrev SubOne {A S : Type*} [Semigroup S] (L : Set (Word A))
    (s : PosWord A →ₙ* S) := PositiveWordSubst L s

structure TwoContext (A : Type*) where
  left : Word A
  gap : PosWord A
  right : Word A

def TwoContext.fill {A : Type*} (c : TwoContext A) (x y : PosWord A) : Word A :=
  c.left * x.val * c.gap.val * y.val * c.right

def TwoDist {A : Type*} (L : Set (Word A))
    (x₁ x₂ y₁ y₂ : PosWord A) : Prop :=
  ∀ c : TwoContext A, c.fill x₁ x₂ ∈ L ↔ c.fill y₁ y₂ ∈ L

def SubTwo {A S : Type*} [Semigroup S] (L : Set (Word A))
    (s : PosWord A →ₙ* S) : Prop :=
  ∀ {x₁ x₂ y₁ y₂}, s x₁ = s y₁ → s x₂ = s y₂ →
    (∃ c : TwoContext A, c.fill x₁ x₂ ∈ L ∧ c.fill y₁ y₂ ∈ L) →
    TwoDist L x₁ x₂ y₁ y₂

theorem subOne_singleton {A S : Type*} [Semigroup S]
    (s : PosWord A →ₙ* S) (w : Word A) : SubOne ({w} : Set (Word A)) s := by
  intro x y _ h
  obtain ⟨l,r,hx,hy⟩ := h
  have he : l*x.val*r = l*y.val*r :=
    (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
  have hf : x.val=y.val := mul_left_cancel (mul_right_cancel he)
  rw [hf]
  exact WordDist.refl y.val

/-- The universal intersection at one hole does not identify
distinct literal spellings, even if a typing identifies them. -/
theorem one_hole_separates {A S : Type*} [Semigroup S]
    (s : PosWord A →ₙ* S) {x y : Word A}
    (h : ∀ L, SubOne L s → WordDist L x y) : x=y := by
  have hh := h {x} (subOne_singleton s x) 1 1
  have hx : (1 : Word A)*x*1 ∈ ({x} : Set (Word A)) := by simp
  simpa [eq_comm] using hh.mp hx

theorem subTwo_refine {A S T : Type*} [Semigroup S] [Semigroup T]
    {L : Set (Word A)} {s : PosWord A →ₙ* S} {t : PosWord A →ₙ* T}
    (h : SubTwo L s) (href : ∀ {u v}, t u=t v → s u=s v) : SubTwo L t :=
  fun h₁ h₂ hshare => h (href h₁) (href h₂) hshare

/-- The reduction may preserve an independent observation by using
the product morphism, without strengthening the language promise. -/
def joint {A S T : Type*} [Semigroup S] [Semigroup T]
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) : PosWord A →ₙ* (S × T) where
  toFun w := (s w,t w)
  map_mul' a b := Prod.ext (map_mul s a b) (map_mul t a b)

theorem subTwo_joint {A S T : Type*} [Semigroup S] [Semigroup T]
    {L : Set (Word A)} {s : PosWord A →ₙ* S} (t : PosWord A →ₙ* T)
    (h : SubTwo L s) : SubTwo L (joint s t) :=
  subTwo_refine h (fun he => congrArg Prod.fst he)

end KuriyamaMathlib.TypedWords
