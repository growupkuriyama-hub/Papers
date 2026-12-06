import P10.SensitivityCutoff
import P10.UnaryCycle
open P10
local instance : Fintype unaryCycleSig.Symbol := (inferInstance : Fintype Bool)

-- No named constant other than 0; the unary increment reaches both values.
-- A suitable hole switch is visible, but a unary chain cannot contain two holes.
#guard computeCancellationNumber (unaryCycleObserver 2 (by decide)) == some 2
