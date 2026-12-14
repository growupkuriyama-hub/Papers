import P13.Stage5ReesRatio
import Mathlib.GroupTheory.Perm.Basic

open P13.AppendixRees.Stage5

private def x : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def y : Equiv.Perm (Fin 3) := Equiv.swap 1 2

-- Test on noncommuting factors, not an abelian proxy for the manuscript.
example : (x*y) 0 ≠ (y*x) 0 := by decide

example : ((x*y)⁻¹*(x*x)) 0 = (y⁻¹*x) 0 := by
  rw [common_left_ratio]

#check @ratio_prefix
#check @ratio_product
