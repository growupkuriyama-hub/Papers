import P11.RankedAlphabet

open P11.GroundTrees P11.GroundTrees.MarkerDecoder

private def ranks (n : Nat) : Option Nat :=
  if n < 2 then some 0 else if n = 2 then some 2 else none

private local instance (t : Tree) : Decidable (alphabetTree ranks t) := alphabetDecision ranks t

private def a : LegalValue ranks 0 := ⟨⟨.node 0 [],by decide⟩,by decide⟩
private def b : LegalValue ranks 0 := ⟨⟨.node 2 [],by decide⟩,by decide⟩
private def left : LegalValue ranks 1 := ⟨⟨.node 4 [parameter 0,b.val.val],by decide⟩,by decide⟩
private def right : LegalValue ranks 1 := ⟨⟨.node 4 [a.val.val,parameter 0],by decide⟩,by decide⟩
private def wrongLeft : LegalValue ranks 1 := ⟨⟨.node 4 [b.val.val,parameter 0],by decide⟩,by decide⟩
private def wrongArity : RankValue 0 := ⟨.node 0 [.node 0 []],by decide⟩

private def source : LegalUnarySource (k := 1) (i := 1) (out := 0) ranks
    (fun x => legalPlugOne x a) where
  outer := .call 0 [(0,.term 0 [])]
  ready := by
    intro x
    change _ ∧ _ ∧ ∃ t, unaryInput x.val 0 = some t ∧ _ ∧ _
    exact ⟨List.Perm.refl _,⟨⟨rfl,trivial⟩,trivial⟩,
      x.val.val,rfl,x.val.property,x.property⟩
  oneCall := List.Perm.refl _
  params := List.Perm.refl _
  agrees := by
    intro x
    change instantiate (fun j => (lookup [(0,a.val.val)] Prod.fst j).map Prod.snd) x.val.val =
      some (plugOne x.val a.val).val
    have he : (fun j => (lookup [(0,a.val.val)] Prod.fst j).map Prod.snd) = oneEnv a.val := by
      funext j
      by_cases hj : j = 0 <;> simp [lookup,oneEnv,hj,eq_comm]
    rw [he]
    exact plugOne_spec _ _

example : (legalPlugOne left a).val.val = .node 4 [a.val.val,b.val.val] := by native_decide
example : (legalPlugOne right a).val.val = .node 4 [a.val.val,a.val.val] := by native_decide
example :
    ∃ t ∈ recoveredTemplates ranks [1] 0 (legalPlugOne left a).val.val,
      normalOuter (detach t) = normalOuter source.outer := source.recover left
example :
    ∃ t ∈ recoveredTemplates ranks [1] 0 (legalPlugOne right a).val.val,
      normalOuter (detach t) = normalOuter source.outer := source.recover right
example : left ∈ legalChoices (by decide : 1 ≤ 1) (legalPlugOne left a) := by native_decide
example : wrongLeft ∉ legalChoices (by decide : 1 ≤ 1) (legalPlugOne left a) := by native_decide
example : ¬ alphabetTree ranks wrongArity.val := by decide
example : ¬ SourceReady ranks (unaryInput wrongArity) (.call 0 []) :=
  call_requires_legal wrongArity [] (by decide)
