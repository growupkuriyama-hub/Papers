import P11.TwoTrackPaddedConfigurations

open P11.Complexity.WorkTape
open PowerWord

private def live : Packed 2 2 2 := some (some (1,2,0,5))
private def e : Fields 1 2 2 2 := encode (q:=2) (n:=2) (k:=2) (h:=1) (ell:=2) (r:=2)
  (by decide) (by decide) (by decide) live

example : decode? (q:=2) (n:=2) (k:=2) e=some live := by native_decide
example : (flat 1 2 2 2 e).val=709 := by native_decide
example : decode? (q:=2) (n:=2) (k:=2) ((3,0,0,0,0) : Fields 1 2 2 2)=none := by native_decide
example : decode? (q:=1) (n:=2) (k:=2) ((2,1,0,0,0) : Fields 1 2 2 2)=none := by native_decide
example : (matrixCoords 3 (29 : Fin (2^3*2^3)))=(3,5) := by native_decide

private def edge (x y : Fin 4) : Bool := x==2 && y==3

example : virtualRead 2 edge 0 1 0=some .leftEnd := by native_decide
example : virtualRead 2 edge 0 1 5=some (.bit false) := by native_decide
example : virtualRead 2 edge 0 1 7=some (.bit true) := by native_decide
example : virtualRead 2 edge 0 1 20=some (.bit true) := by native_decide
example : virtualRead 2 edge 0 1 25=some .rightEnd := by native_decide
example : virtualRead 2 edge 0 1 26=none := by native_decide
