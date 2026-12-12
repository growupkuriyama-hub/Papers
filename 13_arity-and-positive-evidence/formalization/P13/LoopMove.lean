import P13.Arity

/-! Soundness of the two local rewrites in the proof of Paper 13,
Theorem "Uniform reduction". No grammar or finiteness is needed. -/
namespace P13

open P11.FixedTyping

variable {A S : Type*} [Semigroup S]

private theorem append_ne_empty_left (x y : Word A) (hx : x ≠ 1) :
    x*y ≠ 1 := by
  intro he
  have hh := congrArg FreeMonoid.length he
  simp only [FreeMonoid.length_mul,FreeMonoid.length_one] at hh
  exact hx (FreeMonoid.length_eq_zero.mp (by omega))

private theorem append_ne_empty_right (x y : Word A) (hy : y ≠ 1) :
    x*y ≠ 1 := by
  intro he
  have hh := congrArg FreeMonoid.length he
  simp only [FreeMonoid.length_mul,FreeMonoid.length_one] at hh
  exact hy (FreeMonoid.length_eq_zero.mp (by omega))

/-- The middle is allowed to be empty. The proof works for a
positive anchor, and the manuscript uses a one-letter anchor. -/
structure LoopCut (A : Type*) where
  pre : PosWord A
  anchor : PosWord A
  middle : Word A
  post : PosWord A

namespace LoopCut

variable (D : LoopCut A)

def u : Word A := D.anchor.val * D.middle
def v : Word A := D.middle * D.anchor.val

def leftLong : PosWord A :=
  ⟨D.pre.val * D.u,append_ne_empty_left _ _ D.pre.property⟩

def rightLong : PosWord A :=
  ⟨D.v * D.post.val,append_ne_empty_right _ _ D.post.property⟩

def z (n : ℕ) : Word A := D.pre.val * D.u^n * D.anchor.val * D.post.val

def Agrees (s : PosWord A →ₙ* S) : Prop :=
  s D.pre=s D.leftLong ∧ s D.rightLong=s D.post

def OccursIn (L : Set (Word A)) : Prop :=
  ∃ l r : Word A, l * D.z 1 * r ∈ L

/-- The same occurrence licenses the two cuts with the anchor as
gap. Subsequently the gap can be *any* positive word. -/
theorem move (s : PosWord A →ₙ* S) {L : Set (Word A)}
    (hs : D.Agrees s) (hL : SubTwo L s) (hOcc : D.OccursIn L) :
    TwoDist L D.pre D.rightLong D.leftLong D.post := by
  obtain ⟨l,r,hr⟩ := hOcc
  apply hL hs.1 hs.2
  refine ⟨⟨l,D.anchor,r⟩,?_,?_⟩
  · simpa only [TwoContext.fill,z,u,v,rightLong,pow_one,mul_assoc] using hr
  · simpa only [TwoContext.fill,z,leftLong,pow_one,mul_assoc] using hr

theorem type_move (s : PosWord A →ₙ* S) (hs : D.Agrees s) (y : Word A) :
    extendTyping s (D.pre.val * y * D.rightLong.val) =
    extendTyping s (D.leftLong.val * y * D.post.val) := by
  simp only [map_mul,extendTyping_pos,hs.1,hs.2]

def gapForward (X : Word A) : PosWord A :=
  ⟨D.u * D.anchor.val * D.post.val * X * D.pre.val * D.anchor.val,
    append_ne_empty_right _ _ D.anchor.property⟩

def gapBackward (X : Word A) : PosWord A :=
  ⟨D.anchor.val * D.post.val * X * D.pre.val * D.u * D.anchor.val,
    append_ne_empty_right _ _ D.anchor.property⟩

private theorem forward_dist (s : PosWord A →ₙ* S) {L : Set (Word A)}
    (hs : D.Agrees s) (hL : SubTwo L s) (hOcc : D.OccursIn L) (X : Word A) :
    WordDist L (D.z 1*X*D.z 1) (D.z 2*X*D.z 0) := by
  intro l r
  simpa only [TwoContext.fill,gapForward,z,u,v,leftLong,rightLong,pow_one,pow_two,
    pow_zero,mul_one,mul_assoc] using D.move s hs hL hOcc ⟨l,D.gapForward X,r⟩

private theorem backward_dist (s : PosWord A →ₙ* S) {L : Set (Word A)}
    (hs : D.Agrees s) (hL : SubTwo L s) (hOcc : D.OccursIn L) (X : Word A) :
    WordDist L (D.z 1*X*D.z 1) (D.z 0*X*D.z 2) := by
  intro l r
  simpa only [TwoContext.fill,gapBackward,z,u,v,leftLong,rightLong,pow_one,pow_two,
    pow_zero,mul_one,mul_assoc] using (D.move s hs hL hOcc ⟨l,D.gapBackward X,r⟩).symm

/-- The spare occurrence is present on both sides. Thus acceptance of
either spelling, not just of the source spelling, licenses the move. -/
private theorem spare {L : Set (Word A)} {x y : Word A}
    (h : D.OccursIn L → WordDist L x y) (Y : Word A) :
    WordDist L (x*Y*D.z 1) (y*Y*D.z 1) := by
  intro l r
  constructor
  · intro hx
    have ho : D.OccursIn L := ⟨l*x*Y,r,by simpa only [mul_assoc] using hx⟩
    have hh := (h ho l (Y*D.z 1*r)).mp (by simpa only [mul_assoc] using hx)
    simpa only [mul_assoc] using hh
  · intro hy
    have ho : D.OccursIn L := ⟨l*y*Y,r,by simpa only [mul_assoc] using hy⟩
    have hh := (h ho l (Y*D.z 1*r)).mpr (by simpa only [mul_assoc] using hy)
    simpa only [mul_assoc] using hh

theorem forward_with_spare (s : PosWord A →ₙ* S) (hs : D.Agrees s) (X Y : Word A) :
    ∀ L, SubTwo L s → WordDist L (D.z 1*X*D.z 1*Y*D.z 1)
      (D.z 2*X*D.z 0*Y*D.z 1) :=
  fun _ hL => D.spare (fun h => D.forward_dist s hs hL h X) Y

theorem backward_with_spare (s : PosWord A →ₙ* S) (hs : D.Agrees s) (X Y : Word A) :
    ∀ L, SubTwo L s → WordDist L (D.z 1*X*D.z 1*Y*D.z 1)
      (D.z 0*X*D.z 2*Y*D.z 1) :=
  fun _ hL => D.spare (fun h => D.backward_dist s hs hL h X) Y

theorem forward_type (s : PosWord A →ₙ* S) (hs : D.Agrees s) (X : Word A) :
    extendTyping s (D.z 1*X*D.z 1)=extendTyping s (D.z 2*X*D.z 0) := by
  simpa only [gapForward,z,u,v,leftLong,rightLong,pow_one,pow_two,pow_zero,mul_one,mul_assoc]
    using D.type_move s hs (D.gapForward X).val

theorem backward_type (s : PosWord A →ₙ* S) (hs : D.Agrees s) (X : Word A) :
    extendTyping s (D.z 1*X*D.z 1)=extendTyping s (D.z 0*X*D.z 2) := by
  simpa only [gapBackward,z,u,v,leftLong,rightLong,pow_one,pow_two,pow_zero,mul_one,mul_assoc]
    using (D.type_move s hs (D.gapBackward X).val).symm

theorem forward_length (X Y : Word A) :
    (D.z 1*X*D.z 1*Y*D.z 1).length=(D.z 2*X*D.z 0*Y*D.z 1).length := by
  simp only [z,pow_one,pow_two,pow_zero,mul_one,FreeMonoid.length_mul]
  omega

theorem backward_length (X Y : Word A) :
    (D.z 1*X*D.z 1*Y*D.z 1).length=(D.z 0*X*D.z 2*Y*D.z 1).length := by
  simp only [z,pow_one,pow_two,pow_zero,mul_one,FreeMonoid.length_mul]
  omega

end LoopCut
end P13
