import P10.ConjunctiveDecision
open P10

#guard @decide _ (restrictedConjunctionDecidable (namedBinaryObserver (fun x y : Bool => x && y)) true true)
#guard !(@decide _ (hasConjunctiveContextDecidable (namedBinaryObserver (fun x y : Bool => x ^^ y))))
