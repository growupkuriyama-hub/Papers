import P10.TwoValueDecision
open P10

#guard @decide _ (relativeTwoValueDecidable (namedBinaryObserver (fun x y : Bool => x && y)))
#guard !(@decide _ (relativeTwoValueDecidable (namedBinaryObserver (fun x y : Bool => x ^^ y))))
