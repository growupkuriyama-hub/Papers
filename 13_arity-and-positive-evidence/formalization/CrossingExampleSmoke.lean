import P13.CrossingGrammar
import P13.CrossingPumping

open P13.Examples.Crossing

#guard word 2 1 == [0,0,1,2,3,3,4]
#guard word 1 2 == [0,1,1,2,3,4,4]
#guard (word 2 1).count 0 == (word 2 1).count 3
#guard (word 1 2).count 2 == 1

example : P13.MCFG.Grammar.Good grammar := grammar_good
example : ¬PumpingDown wellFormed := crossing_not_pumping_down
