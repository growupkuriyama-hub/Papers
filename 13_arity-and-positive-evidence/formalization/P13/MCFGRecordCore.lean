import P13.CompletionWeight
import P13.UniformReduction

/-! The algebraic part of Lemma 4.5. Once a collection trace has
produced a common layout, normalization fixes its residues. The
headed powers are compared in the resulting whole context. The
geometric construction of that collection trace is separate. -/
namespace P13.MCFG.Record

open P11.FixedTyping
open P11.FixedTyping.LowerCodeWords (len_pow)
open P13.TupleContext
open P13.Completion

variable {A S T : Type*} [Semigroup S] [Semigroup T]

def positivePower (u : PosWord A) (extra : ℕ) : PosWord A :=
  ⟨u.val^(extra+1),by
    intro h
    have hlen := congrArg FreeMonoid.length h
    rw [len_pow,FreeMonoid.length_one] at hlen
    exact u.property (FreeMonoid.length_eq_zero.mp ((Nat.mul_eq_zero.mp hlen).resolve_right
      (Nat.succ_ne_zero _)))⟩

theorem positivePower_type {B : Type*} [Semigroup B] (s : PosWord A →ₙ* B)
    (u : PosWord A) (h : s u*s u=s u) (extra : ℕ) : s (positivePower u extra)=s u := by
  induction extra with
  | zero => congr 1
  | succ n ih =>
    have he : positivePower u (n+1) = positivePower u n * u :=
      Subtype.ext (pow_succ _ (n+1))
    rw [he,map_mul,ih,h]

def heads {h : ℕ} (blocks : Tuple A h) (extra : Fin h → ℕ) : Tuple A h :=
  fun i => positivePower (blocks i) (extra i)

theorem heads_type {B : Type*} [Semigroup B] (s : PosWord A →ₙ* B) {h : ℕ}
    (blocks : Tuple A h) (idem : ∀ i, s (blocks i)*s (blocks i)=s (blocks i))
    (extra : Fin h → ℕ) : type s (heads blocks extra)=type s blocks :=
  funext fun i => positivePower_type s (blocks i) (idem i) (extra i)

abbrev Fragment (A : Type*) (d : ℕ) := List (Token A d)

private theorem Fragment.pos_length {d : ℕ} (r : Tuple A d) {f : Fragment A d}
    (hf : f≠[]) : spelling r f≠1 := by
  cases f with
  | nil => exact (hf rfl).elim
  | cons head tail =>
    intro he
    have hl := congrArg FreeMonoid.length he
    change (head.at r*spelling r tail).length = (1 : Word A).length at hl
    simp only [FreeMonoid.length_mul,FreeMonoid.length_one] at hl
    have ht : (head.at r).length=0 := by omega
    cases head with
    | letter a => simp [Token.at] at ht
    | hole i => exact (r i).property (FreeMonoid.length_eq_zero.mp ht)

structure Layout (A : Type*) (h d : ℕ) where
  left : Fragment A d
  gaps : Fin (h-1) → {f : Fragment A d // f≠[]}
  right : Fragment A d

def Layout.context {h d : ℕ} (layout : Layout A h d) (fillings : Tuple A d) : TupleContext A h :=
  ⟨spelling fillings layout.left,
    fun i => ⟨spelling fillings (layout.gaps i).val,Fragment.pos_length fillings (layout.gaps i).property⟩,
    spelling fillings layout.right⟩

/-- Length-preserving word-distribution equivalence. It can be
transported through a list of components and fixed letters. -/
structure Mirrors (L : Set (Word A)) (x y : Word A) : Prop where
  length_eq : x.length=y.length
  dist : WordDist L x y

namespace Mirrors
variable {L : Set (Word A)} {x x' y y' : Word A}

theorem refl (L : Set (Word A)) (x : Word A) : Mirrors L x x :=
  ⟨rfl,WordDist.refl _⟩

theorem mul (h : Mirrors L x x') (g : Mirrors L y y') : Mirrors L (x*y) (x'*y') := by
  refine ⟨?_,(h.dist.append_right y).trans (g.dist.append_left x')⟩
  simp only [FreeMonoid.length_mul,h.length_eq,g.length_eq]

theorem membership (h : Mirrors L x y) : x∈L ↔ y∈L := by
  simpa only [one_mul,mul_one] using h.dist 1 1

end Mirrors

private theorem spelling_mirror {L : Set (Word A)} {d : ℕ} {r s : Tuple A d}
    (h : ∀ i, Mirrors L (r i).val (s i).val) (f : Fragment A d) :
    Mirrors L (spelling r f) (spelling s f) := by
  induction f with
  | nil => exact .refl _ _
  | cons a ps ih =>
    change Mirrors L (a.at r*spelling r ps) (a.at s*spelling s ps)
    refine Mirrors.mul ?_ ih
    cases a with
    | letter => exact .refl _ _
    | hole i => exact h i

private theorem fold_mirror {L : Set (Word A)} (h : ℕ) (x y : Fin h → Word A)
    (eq : ∀ i, Mirrors L (x i) (y i)) :
    Mirrors L (List.ofFn x).prod (List.ofFn y).prod := by
  induction h with
  | zero => exact .refl _ _
  | succ h ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons]
    exact (eq 0).mul (ih (fun i => x i.succ) (fun i => y i.succ) (fun i => eq i.succ))

theorem Layout.fill_mirrors {L : Set (Word A)} {h d : ℕ} (layout : Layout A h d)
    {r s : Tuple A d} (hR : ∀ i, Mirrors L (r i).val (s i).val) (x : Tuple A h) :
    Mirrors L ((layout.context r).fill x) ((layout.context s).fill x) := by
  unfold TupleContext.fill
  refine ((spelling_mirror hR _).mul (fold_mirror h _ _ fun i => ?_)).mul (spelling_mirror hR _)
  apply Mirrors.mul (Mirrors.refl L _)
  by_cases hi : i.val<h-1
  · simp only [hi,dif_pos,Layout.context]
    exact spelling_mirror hR _
  · simp only [hi,dif_neg]
    exact .refl _ _

section Normalization

variable [DecidableEq A] [Fintype A] [DecidableEq S] [Fintype S] [DecidableEq T] [Fintype T]
variable (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)

def normalResidue (w : PosWord A) : PosWord A :=
  ⟨Collect.normalize (joint s t) w.val,by
    intro h
    exact w.property (FreeMonoid.length_eq_zero.mp
      ((Collect.normalize_sound (joint s t) _).length_eq.trans (by rw [h,FreeMonoid.length_one])))⟩

def normalRecord {d : ℕ} (r : Tuple A d) : Tuple A d :=
  fun i => normalResidue s t (r i)

theorem normalResidue_mirror {L : Set (Word A)} (h : SubTwo L s) (w : PosWord A) :
    Mirrors L w.val (normalResidue s t w).val := by
  have hs := Collect.normalize_sound (joint s t) w.val
  exact ⟨hs.length_eq,hs.dist L (subTwo_joint t h)⟩

/-- If the collection stage has produced a shared literal/gap
layout and legal original occurrences for the headed powers,
equal records force equal remaining word lengths. The observed
test is required only on the original shortest completion, not
on either of the collected intermediate words. -/
theorem equal_records_equal_length {L : Set (Word A)} {h d upper : ℕ}
    {p : List (Atom A T)} {W : Word A}
    (hSub : SubUpTo s L upper) (hTwo : 2≤upper) (hh : 0<h) (hAr : h≤upper)
    (hMin : Shortest t L p W) (layout : Layout A h d)
    (blocks : Tuple A h)
    (idemS : ∀ i, s (blocks i)*s (blocks i)=s (blocks i))
    (idemT : ∀ i, t (blocks i)*t (blocks i)=t (blocks i))
    (raw₁ raw₂ : Tuple A d) (lift₁ lift₂ : Fin h → ℕ)
    (same : normalRecord s t raw₁=normalRecord s t raw₂)
    (o₁ : Occurrence t p W (heads blocks lift₁)) (o₂ : Occurrence t p W (heads blocks lift₂))
    (ok₁ : (layout.context raw₁).accepts L (heads blocks lift₁))
    (ok₂ : (layout.context raw₂).accepts L (heads blocks lift₂)) :
    ((layout.context raw₁).fill (heads blocks lift₁)).length =
      ((layout.context raw₂).fill (heads blocks lift₂)).length := by
  have h2 : SubTwo L s := (subAt_two_iff s L).mp (hSub 2 (by omega) hTwo)
  have m₁ := layout.fill_mirrors (fun i => normalResidue_mirror s t h2 (raw₁ i)) (heads blocks lift₁)
  have m₂ := layout.fill_mirrors (fun i => normalResidue_mirror s t h2 (raw₂ i)) (heads blocks lift₂)
  change Mirrors L ((layout.context raw₁).fill (heads blocks lift₁))
    ((layout.context (normalRecord s t raw₁)).fill (heads blocks lift₁)) at m₁
  change Mirrors L ((layout.context raw₂).fill (heads blocks lift₂))
    ((layout.context (normalRecord s t raw₂)).fill (heads blocks lift₂)) at m₂
  rw [←same] at m₂
  have hw := context_determines_weight hSub hh hAr hMin o₁ o₂
    ((heads_type s blocks idemS _).trans (heads_type s blocks idemS _).symm)
    ((heads_type t blocks idemT _).trans (heads_type t blocks idemT _).symm)
    ⟨layout.context (normalRecord s t raw₁),m₁.membership.mp ok₁,m₂.membership.mp ok₂⟩
  rw [m₁.length_eq,m₂.length_eq,length_fill,length_fill,hw]

theorem equal_records_equal_savings {L : Set (Word A)} {h d upper : ℕ}
    {p : List (Atom A T)} {W : Word A}
    (hSub : SubUpTo s L upper) (hTwo : 2≤upper) (hh : 0<h) (hAr : h≤upper)
    (hMin : Shortest t L p W) (layout : Layout A h d)
    (blocks : Tuple A h)
    (idemS : ∀ i, s (blocks i)*s (blocks i)=s (blocks i))
    (idemT : ∀ i, t (blocks i)*t (blocks i)=t (blocks i))
    (raw₁ raw₂ : Tuple A d) (lift₁ lift₂ : Fin h → ℕ)
    (same : normalRecord s t raw₁=normalRecord s t raw₂)
    (o₁ : Occurrence t p W (heads blocks lift₁)) (o₂ : Occurrence t p W (heads blocks lift₂))
    (ok₁ : (layout.context raw₁).accepts L (heads blocks lift₁))
    (ok₂ : (layout.context raw₂).accepts L (heads blocks lift₂))
    (cost₁ cost₂ : ℕ)
    (length₁ : ((layout.context raw₁).fill (heads blocks lift₁)).length+cost₁=W.length)
    (length₂ : ((layout.context raw₂).fill (heads blocks lift₂)).length+cost₂=W.length) :
    cost₁=cost₂ := by
  have h := equal_records_equal_length s t hSub hTwo hh hAr hMin layout blocks idemS idemT
    raw₁ raw₂ lift₁ lift₂ same o₁ o₂ ok₁ ok₂
  omega

end Normalization

/-- Once equal records are known to give equal savings, inclusion
of the covered original positions and equal inserted lengths
force equality of the cover (the final clause of Lemma 4.5). -/
theorem equal_saved_length_equal_cover {Pos : Type*} {C D : Finset Pos}
    (h : C⊆D) {i₁ i₂ s₁ s₂ : ℕ} (hi : i₁=i₂) (hs : s₁=s₂)
    (covered₁ : C.card=i₁+s₁) (covered₂ : D.card=i₂+s₂) : C=D := by
  apply Finset.eq_of_subset_of_card_le h
  omega

end P13.MCFG.Record
