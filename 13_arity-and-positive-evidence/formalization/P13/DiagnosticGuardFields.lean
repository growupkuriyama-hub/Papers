import P13.DiagnosticEdgeJob
import P13.PhysicalGuardPlan

/-! Explicit structural guards for the diagnostic edge dispatcher.
Each guard is a fixed conjunction of column comparisons; the only
non-field operand is the old countdown minus one. A zero-count guard
prevents the saturated subtraction from enabling a false read edge. -/
namespace P13.Diagnostics.Indexed.TransitionTape
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape.TwoTrack P11.Complexity.WorkTape.TwoTrack.Wide
open P11.Complexity.WorkTape.TwoTrack.Counter (value)

abbrev RunningFields (n m b : ℕ) := Fin 3×Ticket (Fin n) (Fin m)×(Fin n×Fin n)×Fin (b+1)

inductive VertexField
  | phase | p | q | z | a | b | x | y | fuel
  deriving DecidableEq

def fieldValue {n m b : ℕ} (u : RunningFields n m b) : VertexField→ℕ
  | .phase => u.1.val
  | .p => u.2.1.pair.1.val
  | .q => u.2.1.pair.2.val
  | .z => u.2.1.2.1.val
  | .a => u.2.1.a.val
  | .b => u.2.1.b.val
  | .x => u.2.2.1.1.val
  | .y => u.2.2.1.2.val
  | .fuel => u.2.2.2.val

inductive GuardPort
  | old (f : VertexField)
  | new (f : VertexField)
  | zero | one | two | full | previous
  deriving DecidableEq

def portValue {n m b : ℕ} (u v : RunningFields n m b) : GuardPort→ℕ
  | .old f => fieldValue u f
  | .new f => fieldValue v f
  | .zero => 0
  | .one => 1
  | .two => 2
  | .full => b
  | .previous => fieldValue u .fuel-1

abbrev FieldTest := GuardPort×GuardPort×Bool

def eqTest (a b : GuardPort) : FieldTest := (a,b,true)
def neTest (a b : GuardPort) : FieldTest := (a,b,false)

def beginGuard : List FieldTest :=
  [neTest (.new .p) (.new .q),neTest (.new .a) (.new .b),
   eqTest (.new .phase) .zero,eqTest (.new .fuel) .full]

def acceptGuard : List FieldTest :=
  [eqTest (.old .phase) .two,eqTest (.old .x) (.old .z),eqTest (.old .y) (.old .z)]

def ticketGuard : List FieldTest :=
  [eqTest (.old .p) (.new .p),eqTest (.old .q) (.new .q),eqTest (.old .z) (.new .z),
   eqTest (.old .a) (.new .a),eqTest (.old .b) (.new .b)]

def readGuard : List FieldTest :=
  [eqTest (.new .phase) (.old .phase),neTest (.old .fuel) .zero,eqTest (.new .fuel) .previous]

def firstGuard : List FieldTest :=
  [eqTest (.old .phase) .zero,eqTest (.new .phase) .one,
   eqTest (.old .x) (.old .p),eqTest (.old .y) (.old .q),eqTest (.new .fuel) .full]

def secondGuard : List FieldTest :=
  [eqTest (.old .phase) .one,eqTest (.new .phase) .two,eqTest (.old .x) (.old .p),
   eqTest (.old .y) (.old .q),eqTest (.new .x) (.old .p),eqTest (.new .y) (.old .q),
   eqTest (.new .fuel) .full]

def fieldTest (values : GuardPort→ℕ) (t : FieldTest) : Bool :=
  (decide (values t.1=values t.2.1) : Bool)==t.2.2

def testFields (values : GuardPort→ℕ) (tests : List FieldTest) : Bool :=
  tests.all (fieldTest values)

def guardRegisters {C : ℕ} (register : GuardPort→Fin C) (tests : List FieldTest) :
    List (RegisterTest C) :=
  tests.map (fun t => (register t.1,register t.2.1,t.2.2))

theorem test_fields_on_bank {C : ℕ} (ws : List (Row C)) (tests : List FieldTest)
    (register : GuardPort→Fin C) (values : GuardPort→ℕ)
    (h : ∀ p, value (column (register p) ws)=values p) :
    (guardRegisters register tests).all (registerTest ws)=testFields values tests := by
  induction tests with
  | nil => rfl
  | cons t ts ih => simp only [guardRegisters,List.map_cons,List.all_cons]
                    change (registerTest ws (register t.1,register t.2.1,t.2.2) &&
                      (guardRegisters register ts).all (registerTest ws))=
                      (fieldTest values t && testFields values ts)
                    rw [ih]
                    simp only [registerTest,fieldTest,h]

private theorem test_cons (vs : GuardPort→ℕ) (t : FieldTest) (ts : List FieldTest) :
    testFields vs (t::ts)=true ↔ fieldTest vs t=true ∧ testFields vs ts=true := by
  exact Iff.of_eq (Bool.and_eq_true _ _)

private theorem eq_test (vs : GuardPort→ℕ) (p q : GuardPort) :
    fieldTest vs (eqTest p q)=true ↔ vs p=vs q := by simp [fieldTest,eqTest]

private theorem ne_test (vs : GuardPort→ℕ) (p q : GuardPort) :
    fieldTest vs (neTest p q)=true ↔ vs p≠vs q := by
  by_cases h : vs p=vs q <;> simp [fieldTest,neTest,h]

private theorem test_nil (vs : GuardPort→ℕ) : testFields vs []=true ↔ True := by
  exact ⟨fun _ => trivial, fun _ => rfl⟩

theorem begin_guard_exact {n m b : ℕ} (u v : RunningFields n m b) :
    testFields (portValue u v) beginGuard=true ↔ v.2.1.Valid ∧ v.1=0 ∧ v.2.2.2=full b := by
  simp only [beginGuard,test_cons,test_nil,ne_test,eq_test,and_true,portValue,fieldValue,Ticket.Valid,
    ← Fin.val_inj,Fin.val_zero]
  simp only [ne_eq,Fin.val_inj,full,Fin.val_mk,and_assoc]

theorem accept_guard_exact {n m b : ℕ} (u v : RunningFields n m b) :
    testFields (portValue u v) acceptGuard=true ↔ u.1=2 ∧ u.2.2.1=u.2.1.diag := by
  rcases u with ⟨_,_,⟨_,_⟩,_⟩
  simp only [acceptGuard,test_cons,test_nil,eq_test,and_true,portValue,fieldValue,Ticket.diag,
    Prod.mk.injEq,← Fin.val_inj]
  rfl

theorem ticket_guard_exact {n m b : ℕ} (u v : RunningFields n m b) :
    testFields (portValue u v) ticketGuard=true ↔ v.2.1=u.2.1 := by
  rcases u with ⟨_,⟨⟨_,_⟩,_,_,_⟩,_,_⟩
  rcases v with ⟨_,⟨⟨_,_⟩,_,_,_⟩,_,_⟩
  simp only [ticketGuard,test_cons,test_nil,eq_test,and_true,portValue,fieldValue,Ticket.pair,
    Ticket.a,Ticket.b,Prod.mk.injEq,Fin.val_inj]
  simp only [eq_comm]
  tauto

theorem read_guard_exact {n m b : ℕ} (u v : RunningFields n m b) :
    testFields (portValue u v) readGuard=true ↔ v.1=u.1 ∧ v.2.2.2.val+1=u.2.2.2.val := by
  simp only [readGuard,test_cons,test_nil,eq_test,ne_test,and_true,portValue,fieldValue,Fin.val_inj]
  exact and_congr_right (fun _ => by omega)

theorem first_guard_exact {n m b : ℕ} (u v : RunningFields n m b) :
    testFields (portValue u v) firstGuard=true ↔
      u.1=0 ∧ v.1=1 ∧ u.2.2.1=u.2.1.pair ∧ v.2.2.2=full b := by
  rcases u with ⟨_,⟨⟨_,_⟩,_,_,_⟩,⟨_,_⟩,_⟩
  simp only [firstGuard,test_cons,test_nil,eq_test,and_true,portValue,fieldValue,Ticket.pair,
    Prod.mk.injEq,← Fin.val_inj]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,⟨c,d⟩,e⟩,fun ⟨a,b,⟨c,d⟩,e⟩ => ⟨a,b,c,d,e⟩⟩

theorem second_guard_exact {n m b : ℕ} (u v : RunningFields n m b) :
    testFields (portValue u v) secondGuard=true ↔
      u.1=1 ∧ v.1=2 ∧ u.2.2.1=u.2.1.pair ∧ v.2.2.1=u.2.1.pair ∧ v.2.2.2=full b := by
  rcases u with ⟨_,⟨⟨_,_⟩,_,_,_⟩,⟨_,_⟩,_⟩
  rcases v with ⟨_,_,⟨_,_⟩,_⟩
  simp only [secondGuard,test_cons,test_nil,eq_test,and_true,portValue,fieldValue,Ticket.pair,
    Prod.mk.injEq,← Fin.val_inj]
  exact ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,⟨c,d⟩,⟨e,f⟩,g⟩,
    fun ⟨a,b,⟨c,d⟩,⟨e,f⟩,g⟩ => ⟨a,b,c,d,e,f,g⟩⟩

end P13.Diagnostics.Indexed.TransitionTape
