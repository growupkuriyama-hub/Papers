import P10.RankDecision
import P10.SwitchCheckerExample

open P10

#guard @decide _ (costRankingExistsDecidable (namedBinaryObserver (fun x _ : Bool => x)))
#guard !(@decide _ (costRankingExistsDecidable (namedBinaryObserver (fun x y : Bool => x && y))))
