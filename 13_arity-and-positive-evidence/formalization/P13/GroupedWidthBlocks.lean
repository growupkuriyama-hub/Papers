import P13.WidthReplay

/-! Group adjacent shortenable blocks without losing the original
cuts. A merged block still admits a strict shortening, and the
two colour coordinates multiply in the original order. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.Observation

variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}
variable [Semigroup T]

namespace ShortBlock

def join {l m r : ℕ} (b : ShortBlock p l m) (c : ShortBlock p m r) : ShortBlock p l r where
  pos := b.pos.trans c.pos
  fit := c.fit
  edit := b.edit.append c.edit b.pos.le c.pos.le
  shorter := by
    rw [ParseChange.factor_append,List.length_append]
    have hb := b.shorter
    have hc := c.shorter
    have hb' := b.pos
    have hc' := c.pos
    omega

theorem joined_after {l m r : ℕ} (b : ShortBlock p l m) (c : ShortBlock p m r) :
    (b.join c).edit.factor=b.edit.factor++c.edit.factor :=
  ParseChange.factor_append b.edit c.edit b.pos.le c.pos.le

theorem joined_before {l m r : ℕ} (b : ShortBlock p l m) (c : ShortBlock p m r) :
    (b.join c).old.factor=b.old.factor++c.old.factor := by
  let d := b.old.append c.old b.pos.le c.pos.le
  calc
    _ = d.factor := rfl
    _ = _ := ParseChange.factor_append b.old c.old b.pos.le c.pos.le

noncomputable def colours {l r : ℕ} (t : PosWord A →ₙ* T) (b : ShortBlock p l r) : WithOne T×WithOne T :=
  (extendTyping t (FreeMonoid.ofList b.old.factor),extendTyping t (FreeMonoid.ofList b.edit.factor))

theorem joined_colours {l m r : ℕ} (t : PosWord A →ₙ* T) (b : ShortBlock p l m) (c : ShortBlock p m r) :
    (b.join c).colours t=b.colours t*c.colours t := by
  apply Prod.ext
  · change extendTyping t (FreeMonoid.ofList (b.join c).old.factor)=_
    rw [joined_before,FreeMonoid.ofList_append,map_mul]
    rfl
  · change extendTyping t (FreeMonoid.ofList (b.join c).edit.factor)=_
    rw [joined_after,FreeMonoid.ofList_append,map_mul]
    rfl

end ShortBlock
end P13.OneHole
