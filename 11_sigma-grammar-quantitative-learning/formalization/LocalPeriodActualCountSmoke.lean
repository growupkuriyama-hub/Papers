import P11.LocalPeriodCountFromSites
import P11.LocalPeriodCountLedger

open P11.FixedTyping
open P11.FixedTyping.BinaryCFG
open P11.FixedTyping.Interchange.Literal
open P11.FixedTyping.Interchange.Literal.GrammarCut
open P11.FixedTyping.LocalPeriod
open FreeMonoid

private def g : P11.FixedTyping.BinaryCFG Unit Nat where
  initial := Set.univ
  terminal := fun _ _ => True
  single := fun _ _ => True
  pair := fun _ _ _ => True

private def leaf (a : Nat) : Parse g () := .leaf (a := a) trivial
private def fork (p q : Parse g ()) : Parse g () := .fork trivial p q
private def letter (i : Fin 3) : List Nat := [i.val+1]
private def root : Parse g () := fork (leaf 1) (fork (leaf 2) (leaf 3))

example : Nonempty (AcceptedCut g letter [] [] (List.finRange 3) 1) := by
  apply AcceptedCut.exists_of_accept
  · exact root.mem_lang (by simp [g])
  · intro i; exact Nat.zero_lt_succ 0
  · exact Nat.zero_lt_succ 0
  · decide

example : (1*(2+(3*1)*5+1)^2)*(3*1+1) ≤
    (4*(1+3*2+1)^2)*1^3*(1*3^2) :=
  count_budget (N:=1) (P:=3) (t:=1) (E:=2) (C:=5) (e:=1) (c:=2) (by decide) (by decide) (by decide) (by decide)
