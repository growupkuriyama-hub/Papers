import P13.UniformReduction
import P13.TupleContext
import Mathlib.Algebra.Group.Subsemigroup.Operations

/-! The common-observer part of Theorem 8.2. Use the computable
finite product; restriction to its image is also surjective, but
not needed by the reduction theorem. The exponent-set and effective
semilinearity parts are independent of this module. -/
namespace P13.BooleanComparison
open P11.FixedTyping P13.TupleContext P13.Collect

variable {A I : Type*} {S : I→Type*} [∀ i, Semigroup (S i)]

def commonTyping (s : ∀ i, PosWord A →ₙ* S i) :
    PosWord A →ₙ* (∀ i, S i) where
  toFun w := fun i => s i w
  map_mul' x y := funext fun i => (s i).map_mul x y

def imageTyping (s : ∀ i, PosWord A →ₙ* S i) :
    PosWord A →ₙ* (commonTyping s).srange := (commonTyping s).srangeRestrict

theorem imageTyping_onto (s : ∀ i, PosWord A →ₙ* S i) : Function.Surjective (imageTyping s) :=
  MulHom.srangeRestrict_surjective _

theorem product_subTwo (s : ∀ i, PosWord A →ₙ* S i)
    (L : I→Set (Word A)) (h : ∀ i, SubTwo (L i) (s i)) (i : I) :
    SubTwo (L i) (commonTyping s) := by
  intro x₁ x₂ y₁ y₂ h₁ h₂ he
  exact h i (congrFun h₁ i) (congrFun h₂ i) he

theorem product_subUpTo (s : ∀ i, PosWord A →ₙ* S i)
    (L : I→Set (Word A)) {d : ℕ} (h : ∀ i, SubUpTo (s i) (L i) d) (i : I) :
    SubUpTo (commonTyping s) (L i) d := by
  intro k hk hkd x y ht hShare
  have hh : type (s i) x=type (s i) y := funext fun j => congrFun (congrFun ht j) i
  exact ⟨ht,(h i k hk hkd hh hShare).2⟩

variable [DecidableEq A] [Fintype A] [Fintype I] [DecidableEq I]
variable [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

def familyNormalize (s : ∀ i, PosWord A →ₙ* S i) : Word A→Word A :=
  normalize (commonTyping s)

theorem familyNormalize_dist (s : ∀ i, PosWord A →ₙ* S i)
    (L : I→Set (Word A)) (hP : ∀ i, SubTwo (L i) (s i))
    (w : Word A) (i : I) : WordDist (L i) w (familyNormalize s w) :=
  (normalize_sound (commonTyping s) w).dist _ (product_subTwo s L hP i)

theorem familyNormalize_membership (s : ∀ i, PosWord A →ₙ* S i)
    (L : I→Set (Word A)) (hP : ∀ i, SubTwo (L i) (s i))
    (w : Word A) : (fun i => w∈L i)=(fun i => familyNormalize s w∈L i) := by
  funext i
  apply propext
  simpa only [one_mul,mul_one] using familyNormalize_dist s L hP w i 1 1

theorem boolean_existence_cover (s : ∀ i, PosWord A →ₙ* S i)
    (L : I→Set (Word A)) (hP : ∀ i, SubTwo (L i) (s i)) :
    ∃ (Reg : RegularExpression A) (bs : List (Word A)),
      (∀ w : Word A, w.toList∈Reg.matches' → Fits bs w) ∧
      (∀ w, (familyNormalize s w).toList∈Reg.matches') ∧
      ∀ (combination : (I→Prop)→Prop),
        (∃ w : Word A, combination (fun i => w∈L i)) ↔
          ∃ w : Word A, Fits bs w ∧ combination (fun i => w∈L i) := by
  obtain ⟨Reg,bs,hB,_,_,hN⟩ := uniform_reduction_metered (commonTyping s) 0
  have hRange (w : Word A) : (familyNormalize s w).toList∈Reg.matches' := by
    have he := (hN w).1
    rwa [normalizeMetered_fst] at he
  refine ⟨Reg,bs,hB,hRange,fun C => ⟨?_,fun ⟨w,_,hw⟩ => ⟨w,hw⟩⟩⟩
  rintro ⟨w,hw⟩
  exact ⟨familyNormalize s w,hB _ (hRange w),(familyNormalize_membership s L hP w) ▸ hw⟩

end P13.BooleanComparison
