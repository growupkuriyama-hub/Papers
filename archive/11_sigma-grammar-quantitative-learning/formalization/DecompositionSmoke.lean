import P11.RankedDecomposition

open P11 P11.GroundTrees P11.GroundTrees.MarkerDecoder

private def B (_ : Fin 1) : Type := Unit
private def h (i : Fin 1) (_ : RankValue i.val) : B i := ()
private instance (i : Fin 1) : DecidableEq (B i) := inferInstanceAs (DecidableEq Unit)
private def ranks (n : Nat) : Option Nat := if n < 2 then some 0 else none
private def a : RankValue 0 := ⟨.node 0 [],by decide⟩
private def b : RankValue 0 := ⟨.node 2 [],by decide⟩
private def z : RankValue 0 := ⟨.node 4 [],by decide⟩
private def constant (x : RankValue 0) : RankedOp (k := 0) h :=
  ⟨0,Fin.elim0,0,fun _ => x,fun _ => (),fun _ => rfl⟩
private def ops : Set (RankedOp (k := 0) h) := {f | f = constant a ∨ f = constant b}

private theorem gen (x : RankValue 0) (hx : x = a ∨ x = b) : Generated ops 0 x :=
  Generated.step (constant x) (by rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl)
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)

private def source (f : RankedOp (k := 0) h) (hf : f ∈ ops) : RankedOp.Presentation f :=
  ⟨Outer.term (if (f.eval (fun j => (Fin.eq_zero (f.arg j)).symm ▸ a)).val = a.val then 0 else 1) [],
    by rcases hf with rfl | rfl <;> intro xs <;> rfl⟩

private def sources : RankedSources ops ranks 1 where
  source := source
  ready := by intro f hf xs; rcases hf with rfl | rfl <;> exact ⟨rfl,True.intro⟩
  profile := by intro f hf; rcases hf with rfl | rfl <;> exact List.Perm.refl _
  params := by intro f hf; rcases hf with rfl | rfl <;> exact List.Perm.refl _
  bounded := by intro f hf; rcases hf with rfl | rfl <;> decide

private def decoder : SemanticDecoder ops 0 where
  value i x := by
    have e : i = 0 := Fin.eq_zero i
    subst i
    exact if ha : x = a then some ⟨x,gen x (Or.inl ha)⟩
      else if hb : x = b then some ⟨x,gen x (Or.inr hb)⟩ else none
  context i o := by
    have e : i = 0 := Fin.eq_zero i
    subst i
    exact if o = .call 0 [] then some ⟨id,.hole _⟩ else none
  operation _ ks o :=
    if ks = [] then
      if o = .term 0 [] then some ⟨constant a,Or.inl rfl⟩
      else if o = .term 1 [] then some ⟨constant b,Or.inr rfl⟩ else none
    else none

private def compiled := (decoder.machine sources).charts.machine

example : (show Finset (RankValue 0) from {b,a}).sort sampleLE = [a,b] := by native_decide
example : (show Finset (RankValue 0) from {a,b}).sort sampleLE = [a,b] := by native_decide
example : (sampleCode (.node 6 [.node 0 [], .node 2 []])).length = 3 := by native_decide
example : sampleCode (.node 6 [.node 0 [], .node 2 []]) ≠
  sampleCode (.node 6 [.node 2 [], .node 0 []]) := by native_decide
example : compiled.accepts ∅ a = false := by native_decide
example : compiled.accepts {a} a = true := by native_decide
example : compiled.accepts {a} b = false := by native_decide
example : compiled.accepts {b,a} a = true := by native_decide
example : compiled.accepts {b,a} b = true := by native_decide
example : compiled.accepts {b,a} z = false := by native_decide
example : compiled.accepts {z} z = false := by native_decide
example : a ∈ compiled.lang {a} := (compiled.correct {a} a).mp (by native_decide)
