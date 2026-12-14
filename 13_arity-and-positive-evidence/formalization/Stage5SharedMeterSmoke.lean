import P13.Stage5ChartBits
import P13.MCFGDecidableSyntax

open P13.MCFG P13.MCFG.FanOne P13.MCFG.Stage5 P13.Lower
open P13.WeightedDerivation (liftCost)

private abbrev Roster := (x : Bool) × Shape Unit Bool (fun _ => 1) x
private def sToA : Roster := ⟨false,shape false [.inr true] (by decide)⟩
private def aToS : Roster := ⟨true,shape true [.inr false] (by decide)⟩
private def aLeaf : Roster := ⟨true,shape true [.inl ()] (by decide)⟩
private def aLong : Roster := ⟨true,shape true [.inl (),.inl (),.inl ()] (by decide)⟩
private def aTwice : Roster := ⟨true,shape true [.inr true,.inr true] (by decide)⟩
private def sCostly : Roster := ⟨false,shape false [.inl (),.inr true] (by decide)⟩
private def roster : Finset Roster := {sToA,aToS,aLeaf,aLong,aTwice,sCostly}

private def G : CountedMCFG Unit Bool where
  grammar := ⟨fun _ => 1,fun _ => Nat.zero_lt_one,fun X => {r | (⟨X,r⟩ : Roster)∈roster}⟩
  start := false
  rootFan := rfl
  ruleTable := roster
  exactRules := fun _ => Iff.rfl
private def names : Bool ≃ Fin 2 := finTwoEquiv.symm

-- The mutually recursive unary rules do not interfere with finite minima.
example : (unmarkedMinima G names).get (names false)=liftCost 1 := by native_decide
example : (unmarkedMinima G names).get (names true)=liftCost 1 := by native_decide
example : (dependencyDistances G names).get (names true)=liftCost 0 := by native_decide

-- A short parallel arc costs zero; the marked costly rule still costs extra.
example : batchCost G names (batchCharts G names) sCostly=liftCost 2 := by native_decide
example : batchCost G names (batchCharts G names) aTwice=liftCost 2 := by native_decide
example : batchCost G names (batchCharts G names) aLong=liftCost 3 := by native_decide
example : batchThickness G names=liftCost 3 := by native_decide

private def rows : BatchRoster G where
  entries := [sToA,aToS,aLeaf,aLong,aTwice,sCostly]
  nodup := by decide
  exact := by intro r; simp [G,roster]

example : (meteredBatchThickness G names rows).value=liftCost 3 := by native_decide

example : (meteredBatchThickness G names rows).value=batchThickness G names :=
  metered_batch_exact G names rows
