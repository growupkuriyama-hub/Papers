import P11.GeneralCFGContraction
import P11.GeneralCFGRepresentatives

namespace P11.FixedTyping.GeneralCFG.LocalSmoke

open FreeMonoid

private def trivialType : FreeMonoid Bool →* ℕ := 1

private def cyclic : GeneralCFG Bool Bool :=
  ⟨{false},{(false,[.inr false]),(false,[])}⟩

private def zeroParse : cyclic.Forest [.inr false] :=
  .step (rhs := []) (by simp [cyclic]) .nil .nil

private def loopParse : cyclic.Forest [.inr false] :=
  .step (rhs := [.inr false]) (by simp [cyclic]) zeroParse .nil

example : ¬ loopParse.NoRepeatedKey trivialType := by
  simp [loopParse,zeroParse,Forest.NoRepeatedKey,Forest.keys,Forest.yield]

example : ∃ p : cyclic.Forest [.inr false], Forest.LexBest trivialType Set.univ p ∧
    p.NoRepeatedKey trivialType :=
  Forest.exists_lexBest trivialType Set.univ ⟨loopParse,Set.mem_univ _⟩

private def siblings : GeneralCFG Bool Bool :=
  ⟨{false},{(false,[.inr true,.inr true]),(true,[.inl true])}⟩

private def siblingParse : siblings.Forest [.inr false] :=
  .step (rhs := [.inr true,.inr true]) (by simp [siblings])
    (.step (rhs := [.inl true]) (by simp [siblings]) (.letter .nil)
      (.step (rhs := [.inl true]) (by simp [siblings]) (.letter .nil) .nil)) .nil

-- A repeat across siblings is not a repeat along a path.
example : siblingParse.NoRepeatedKey trivialType := by
  simp [siblingParse,Forest.NoRepeatedKey,Forest.keys,Forest.yield]

private def G : GeneralCFG Bool Bool :=
  ⟨Finset.univ,{(false,[.inl false]),(true,[.inl true])}⟩

private theorem parse_letter (b : Bool) : G.Parse [.inr b] [b] :=
  Parse.step (rhs := [.inl b]) (by cases b <;> simp [G]) (.letter .nil) .nil

private theorem parse_only (b : Bool) (w : List Bool) (h : G.Parse [.inr b] w) : w = [b] := by
  cases h with
  | @step _ rhs _ u v hr p q =>
    cases q
    have he : (b,rhs) = (false,[.inl false]) ∨ (b,rhs) = (true,[.inl true]) := by
      simpa only [G,Finset.mem_insert,Finset.mem_singleton] using hr
    rcases he with h | h <;>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h <;>
      cases p <;> rename_i p <;> cases p <;> rfl

private theorem lang_spec (w : FreeMonoid Bool) : w ∈ G.lang ↔ w.length = 1 := by
  constructor
  · rintro ⟨b,_,u,hu,rfl⟩
    rw [parse_only b u hu]
    rfl
  · intro h
    change w.toList.length = 1 at h
    generalize uEq : w.toList = u at h
    have hu : u.length = 1 := h
    obtain ⟨b,hu⟩ := List.length_eq_one_iff.mp hu
    refine ⟨b,Finset.mem_univ _,[b],parse_letter b,?_⟩
    exact toList.injective (uEq.trans hu).symm

private def R : Finset (Bool × List Bool) := {(false,[true])}

private theorem safe : G.SafeRepresentatives R trivialType := by
  intro X w h
  have hh : (X,w) = (false,[true]) := by simpa only [R,Finset.mem_singleton] using h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
  refine ⟨by simp,[false],parse_letter false,rfl,?_⟩
  intro u v
  simp only [lang_spec,length_mul]
  rfl

-- The added word was not an old yield at this nonterminal; the
-- untyped sentence set nevertheless remains exactly unchanged.
example : ¬ G.Parse [.inr false] [true] := fun h => by
  have he := parse_only false [true] h
  contradiction

example : (G.withLiterals R).Parse [.inr false] [true] :=
  Parse.step (rhs := [.inl true]) (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(false,[true]),by simp [R],rfl⟩)) (.letter .nil) .nil

example : (G.withLiterals R).lang = G.lang := (adding_representatives safe).1

end P11.FixedTyping.GeneralCFG.LocalSmoke
