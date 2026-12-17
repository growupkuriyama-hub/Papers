import P11.WorkTapePackedArithmeticWrite

open P11.Complexity.WorkTape

example : (packedWrite (13 : Fin 16) (2 : Fin 4) false).val=9 := by decide
example : (packedWrite (13 : Fin 16) (1 : Fin 4) true).val=15 := by decide
example : (packedWrite (13 : Fin 16) (2 : Fin 4) true).val=13 := by decide
example : (packedWrite (13 : Fin 16) (2 : Fin 4) false).val≠13 := by decide
