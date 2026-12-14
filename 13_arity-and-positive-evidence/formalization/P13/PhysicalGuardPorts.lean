import P13.PhysicalDiagnosticPairDecode
import P13.PhysicalEdgeGuards

/-! Bridge the ninth-field tuple produced by physical unpacking
to the named registers consumed by structural guards. A guard
does not use a potentially wrapped predecessor when fuel is zero. -/
namespace P13.Diagnostics.Indexed.TransitionTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape.TwoTrack P11.Complexity.WorkTape.TwoTrack.Wide
open P11.Complexity.WorkTape.TwoTrack.Counter (value)

def fieldColumn : VertexField→Fin 14
  | .fuel => 5
  | .y => 6
  | .x => 7
  | .b => 8
  | .a => 9
  | .z => 10
  | .q => 11
  | .p => 12
  | .phase => 13

theorem decoded_field_register {C n m b : ℕ} (layout : Fin 14↪Fin C) (u : RunningFields n m b)
    (ws : List (Row C)) (h : readOrdinalFields layout ws=expectedFields u) (f : VertexField) :
    value (column (layout (fieldColumn f)) ws)=fieldValue u f := by
  cases f
  · exact congrArg Prod.snd h
  · exact congrArg (fun x : List ℕ×ℕ => x.1[7]?.getD 0) h
  · exact congrArg (fun x : List ℕ×ℕ => x.1[6]?.getD 0) h
  · exact congrArg (fun x : List ℕ×ℕ => x.1[5]?.getD 0) h
  · exact congrArg (fun x : List ℕ×ℕ => x.1[4]?.getD 0) h
  · exact congrArg (fun x : List ℕ×ℕ => x.1[3]?.getD 0) h
  · exact congrArg (fun x : List ℕ×ℕ => x.1[2]?.getD 0) h
  · exact congrArg (fun x : List ℕ×ℕ => x.1[1]?.getD 0) h
  · exact congrArg (fun x : List ℕ×ℕ => x.1[0]?.getD 0) h

def guardPortColumns {C : ℕ} (left right : Fin 14↪Fin C)
    (zero one two full prev : Fin C) : GuardPort→Fin C
  | .old f => left (fieldColumn f)
  | .new f => right (fieldColumn f)
  | .zero => zero
  | .one => one
  | .two => two
  | .full => full
  | .previous => prev

theorem decoded_ports_exact {C n m b : ℕ} (left right : Fin 14↪Fin C)
    (zero one two full prev : Fin C) (u v : RunningFields n m b) (ws : List (Row C))
    (hLeft : readOrdinalFields left ws=expectedFields u) (hRight : readOrdinalFields right ws=expectedFields v)
    (hZ : value (column zero ws)=0) (hO : value (column one ws)=1) (hT : value (column two ws)=2)
    (hF : value (column full ws)=b) (hP : value (column prev ws)=fieldValue u .fuel-1) (p : GuardPort) :
    value (column (guardPortColumns left right zero one two full prev p) ws)=portValue u v p := by
  cases p with
  | old f => exact decoded_field_register left u ws hLeft f
  | new f => exact decoded_field_register right v ws hRight f
  | zero => exact hZ
  | one => exact hO
  | two => exact hT
  | full => exact hF
  | previous => exact hP

theorem zero_fuel_ignores_predecessor {n m b : ℕ} (u v : RunningFields n m b)
    (zeroFuel : fieldValue u .fuel=0) (arbitrary : ℕ) :
    testFields (Function.update (portValue u v) .previous arbitrary) readGuard=false := by
  simp [readGuard,testFields,fieldTest,eqTest,neTest,portValue,zeroFuel]

end P13.Diagnostics.Indexed.TransitionTape
