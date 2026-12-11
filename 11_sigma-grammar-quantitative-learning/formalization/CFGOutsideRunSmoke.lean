import P11.CFGAllTypeRepresentatives

namespace OutsideRunSmoke

open FreeMonoid P11.FixedTyping
open P11.FixedTyping.BinaryCFG.LiteralExtension

inductive Mark where
  | clear
  | hit
  deriving DecidableEq

instance : Fintype Mark where
  elems := {.clear, .hit}
  complete x := by cases x <;> simp

instance : Monoid Mark where
  one := .clear
  mul := fun x y => match x with | .clear => y | .hit => .hit
  mul_assoc := by intro x y z; cases x <;> rfl
  one_mul := by intro x; rfl
  mul_one := by intro x; cases x <;> rfl

def name (b : Bool) : Mark := if b then .hit else .clear
def typing : FreeMonoid Bool →* Mark := FreeMonoid.lift name
def hit (m : Mark) : Prop := m = .hit

theorem hitIdeal : IdealPred hit := by
  constructor
  · intro x y h
    change y = Mark.hit at h
    subst y
    cases x <;> rfl
  · intro x y h
    change x = Mark.hit at h
    subst x
    rfl

theorem no_hit_all_false (w : List Bool) (h : ¬hit (wordValue typing w)) :
    BinaryCFG.AllA false w := by
  induction w with
  | nil => simp [BinaryCFG.AllA]
  | cons b w ih =>
    have he : wordValue typing (b::w) = name b * wordValue typing w := by
      simp only [wordValue,ofList_cons,map_mul,typing]
      rfl
    cases b with
    | false =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hm
      · rfl
      · exact ih (by simpa [he,name] using h) a hm
    | true =>
      exact (h (he.trans rfl)).elim

theorem pure : PureFibre typing hit (· = false) :=
  fun w _ h _ => ⟨false,rfl,no_hit_all_false w h⟩

example : Nonempty (PieceCover (· = false) [false,false,false]
    (outsideRunCoverBound (Fintype.card Mark) 1)) := by
  apply outside_pieceCover_of_pureFibre typing hitIdeal pure (by decide)
  · intro b
    rw [pow_one]
    cases b <;> rfl
  · change Mark.clear ≠ Mark.hit; decide

-- The mixed word has an idempotent value when both letters are
-- neutral, so the hypothesis cannot be dropped even on this monoid.
def withAlias : FreeMonoid Bool →* Mark := FreeMonoid.lift (fun _ => 1)

example : ¬ PureFibre withAlias hit (· = false) := by
  intro hf
  obtain ⟨_,rfl,hp⟩ := hf [false,true] (by simp) (by change Mark.clear ≠ Mark.hit; decide) (by rfl)
  exact Bool.noConfusion (hp true (by simp))

-- The long constant list instantiates the finite-interval theorem
-- with two available colours, and returns strictly different cuts.
example : ∃ i j : ℕ, i < j ∧ j ≤ 9 ∧
    (intervalFactor (List.replicate 9 Mark.hit) i j).prod *
      (intervalFactor (List.replicate 9 Mark.hit) i j).prod =
      (intervalFactor (List.replicate 9 Mark.hit) i j).prod := by
  simpa only [List.length_replicate] using
    (exists_idempotent_interval (List.replicate 9 Mark.hit) (by decide))

end OutsideRunSmoke
