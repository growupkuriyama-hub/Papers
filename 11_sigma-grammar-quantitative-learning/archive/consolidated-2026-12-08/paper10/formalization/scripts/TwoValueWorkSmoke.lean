import P10.TwoValueWork
open P10

#guard (twoValueProfile (namedBinaryObserver (fun x y : Bool => x && y))).1
#guard !(twoValueProfile (namedBinaryObserver (fun x y : Bool => x ^^ y))).1
