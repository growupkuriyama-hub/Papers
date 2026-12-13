import P13.CompletionWeight

open P13 P13.Completion P11.FixedTyping

local instance : Semigroup Bool where
  mul := (· || ·)
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

private def positive (a : Bool) (as : List Bool) : PosWord Bool :=
  ⟨FreeMonoid.ofList (a::as),by
    intro h
    exact List.cons_ne_nil a as (FreeMonoid.ofList.injective h)⟩

private def observe : PosWord Bool →ₙ* Bool where
  toFun w := w.val.toList.any id
  map_mul' x y := by
    change ((x.val*y.val).toList.any id) = (x.val.toList.any id || y.val.toList.any id)
    rw [FreeMonoid.toList_mul,List.any_append]

private def input : Tuple Bool 2 := fun i =>
  if i=0 then positive false [] else positive true []

private def replacement : Tuple Bool 2 := fun i =>
  if i=0 then positive false [false] else positive true [false]

private def ctx : TupleContext Bool 2 := ⟨1,fun _ => positive false [],1⟩

private def recipe : List (Segment Bool Bool 2) :=
  [.slot {false} [.hole 0,.letter false], .slot {true} [.hole 1]]

private def p : List (Atom Bool Bool) := [.slot {false}, .slot {true}]

private def occ : Occurrence observe p (ctx.fill input) input where
  context := ctx
  recipe := recipe
  pattern := rfl
  aligned := rfl
  fills := rfl
  valid q hq := by
    simp only [recipe,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨positive false [false],rfl,rfl⟩
    · exact ⟨positive true [],rfl,rfl⟩

private theorem types_agree : TupleContext.type observe input = TupleContext.type observe replacement := by
  funext i
  by_cases hi : i=0 <;> simp only [TupleContext.type,input,replacement,hi,if_true,if_false] <;> rfl

example : Realizes observe p (ctx.fill replacement) :=
  occ.replacement_realizes types_agree

example : (ctx.fill replacement).toList=[false,false,false,true,false] := by decide

-- The wrong Boolean type does not pass the first occurrence's other test.
example : ¬ passes observe {true} (positive false []).val := by
  rintro ⟨v,hv,hpass⟩
  have hv' : v = positive false [] := Subtype.ext hv
  subst v
  exact Bool.noConfusion (Set.mem_singleton_iff.mp hpass)
