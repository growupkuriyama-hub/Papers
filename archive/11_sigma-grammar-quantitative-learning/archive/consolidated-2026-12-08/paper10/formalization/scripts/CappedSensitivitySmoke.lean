import P10.CappedSensitivity
import P10.ConjunctionCertificate
open P10

#guard !(@decide _ (cancellationBoundDecidable (namedBinaryObserver (fun x y : Bool => x && y)) 2))
#guard @decide _ (cancellationBoundDecidable (namedBinaryObserver (fun x y : Bool => x ^^ y)) 2)
