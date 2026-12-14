import P13.ParikhFiniteLinear
import P13.ParikhLinearCoefficients
import P13.ParikhCFGBridge
import P13.BooleanExponentParikh

open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG P13.Parikh

-- S → a | SS. Short seeds and one fork pump suffice.
private def R : RuleTable Unit Bool :=
  ⟨{()},∅,{((),true)},∅,{((),(),())}⟩

private instance (X : Unit) : Decidable (R.raw.empty X) := Finset.decidableMem X R.empty
private instance (X : Unit) (a : Bool) : Decidable (R.raw.terminal X a) :=
  Finset.decidableMem (X,a) R.letter
private instance (X Y : Unit) : Decidable (R.raw.single X Y) := Finset.decidableMem (X,Y) R.unit
private instance (X Y Z : Unit) : Decidable (R.raw.pair X Y Z) := Finset.decidableMem (X,Y,Z) R.pair

private def roster : Roster Unit Bool :=
  ⟨[()],[false,true],by intro X; cases X; simp,by intro a; cases a <;> simp⟩

private def codes : List (LinearCode ℕ) :=
  linearCodes R.raw (fun _ => (1 : ℕ)) roster ()

example : codes.any (fun c => c.base==1) = true := by native_decide
example : codes.any (fun c => c.base==2 && c.periods.contains 1) = true := by native_decide
example : codes.any (fun c => c.base==0) = false := by native_decide

#check P13.Parikh.small_cut
#check P13.Parikh.linear_history
#check P13.Parikh.linear_codes_exact
#check P13.Parikh.LinearCode.coeff_exact
#check P13.Parikh.cfg_codes_exact

#check P13.BooleanComparison.exponent_codes_exact
