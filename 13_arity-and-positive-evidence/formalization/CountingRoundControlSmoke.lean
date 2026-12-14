import P13.PhysicalCounting.CountingRoundReset

open P13.Diagnostics.Indexed.PhysicalAdapter

-- Zero remaining terminates. A real prepared survey success reaches
-- the flag guard. A true hit increments once; a miss does not.
#guard countingRoundDecision 0 0 == some (.inr ())
#guard countingRoundDecision 0 1 == some (.inl 1)
#guard countingRoundDecision 1 1 == none
#guard countingRoundDecision 5 0 == none
#guard countingRoundDecision 5 1 == some (.inl 6)
#guard countingRoundDecision 6 0 == some (.inl 0)
#guard countingRoundDecision 6 1 == some (.inl 7)
#guard countingRoundDecision 7 1 == none

#check @round_reset_bank
#check @round_survey_call_sound
#check @round_survey_call_complete
