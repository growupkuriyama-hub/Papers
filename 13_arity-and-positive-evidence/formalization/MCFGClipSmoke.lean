import P13.MCFGMarkedBudget
import P13.MCFGPackedResidues

open P13 P13.MCFG P13.MCFG.Record P11.FixedTyping

private def block : PosWord Char :=
  ⟨FreeMonoid.ofList ['a','b'],by
    intro h
    exact List.cons_ne_nil 'a' ['b'] (FreeMonoid.ofList.injective h)⟩

-- A stretch beginning one letter into a copy, and a later stretch
-- ending one letter into a copy. Both lie strictly in the unmarked
-- interior of the original twelve-copy run.
private def first : Candidate block 12 where
  start := 9
  length := 5
  cut := ⟨['b'],2,[],by decide,by decide,by decide,fun _ => ⟨5,rfl⟩⟩
  afterMarks := by decide
  beforeLast := by decide

private def second : Candidate block 12 where
  start := 16
  length := 5
  cut := ⟨[],2,['a'],by decide,by decide,by decide,fun _ => ⟨8,rfl⟩⟩
  afterMarks := by decide
  beforeLast := by decide

private theorem ordered : [first,second].Pairwise fun x y => x.start+x.length≤y.start := by
  refine List.pairwise_cons.mpr ⟨?_,List.pairwise_singleton _ _⟩
  intro z hz
  rw [List.mem_singleton.mp hz]
  decide

example : first.cut.kept=['b','a','b'] := by decide
example : second.cut.kept=['a','b','a'] := by decide

example : ∃ tail : ℕ, 4≤tail ∧ block.val^12=block.val^3*block.val^tail :=
  Candidate.gathered_head_occurs (by decide) ordered

private def cells : List (Span Char) :=
  "babab".toList.map Span.literal

example : ∃ out, Chunk.Pack 2 (Chunk.group cells) out := by
  apply Chunk.pack_group_in_power cells block 12
  · refine ⟨FreeMonoid.ofList ("ab"++"ab"++"ab"++"ab"++"a").toList,
      FreeMonoid.ofList ("ab"++"ab"++"ab"++"ab"++"ab").toList,?_⟩
    apply FreeMonoid.toList.injective
    decide
  · decide
