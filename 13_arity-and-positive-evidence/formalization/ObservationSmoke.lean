import P13.Observation

open P13.Observation P11.FixedTyping

inductive Mark where
  | unmarked
  | marked
  deriving DecidableEq

instance : Semigroup Mark where
  mul x y := match x,y with
    | .unmarked,.unmarked => .unmarked
    | _,_ => .marked
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> decide

def only (x : Mark) : Tests Mark := {{x}}

example : Exposed (only .unmarked) .unmarked := by
  refine ⟨rfl,Mark.marked,⟨rfl,by decide,rfl,rfl⟩,{Mark.unmarked},rfl,1,1,?_,?_⟩
  · exact passes_empty.mpr rfl
  · exact fun h => (by decide : Mark.marked≠Mark.unmarked)
      (Set.mem_singleton_iff.mp (passes_empty.mp h))

private theorem marked_absorbing (p q : WithOne Mark) :
    p * (Mark.marked : WithOne Mark) * q = (Mark.marked : WithOne Mark) := by
  induction p using WithOne.recOneCoe with
  | one =>
    induction q using WithOne.recOneCoe with
    | one => rfl
    | coe q => cases q <;> rfl
  | coe p =>
    induction q using WithOne.recOneCoe with
    | one => cases p <;> rfl
    | coe q => cases p <;> cases q <;> rfl

example (e : Mark) : ¬ Exposed (only .marked) e := by
  rintro ⟨_,k,hk,P,hP,p,q,_,hno⟩
  have hK : k=Mark.marked := by
    cases k with
    | marked => rfl
    | unmarked =>
      cases e with
      | unmarked => exact (hk.2.1 rfl).elim
      | marked => exact (by decide : Mark.marked≠Mark.unmarked) hk.2.2.1 |>.elim
  have hP' : P={Mark.marked} := Set.mem_singleton_iff.mp hP
  subst k
  subst P
  exact hno (by unfold passes; rw [marked_absorbing]; exact Set.mem_image_of_mem _ rfl)
