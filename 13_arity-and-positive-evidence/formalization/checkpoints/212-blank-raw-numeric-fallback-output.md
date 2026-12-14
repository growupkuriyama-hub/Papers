# Checkpoint 212: bad width and domain output from blank

The true blank-start shape loader now calls selected numeric output
gates, not just a pure validator. A parsed correctly shaped source with
positive state count but wrong canonical width produces the fixed
negative target. Separate instantiations also handle an out-of-range
start or empty alphabet on a parsed, correctly shaped source. Each
writer has a physically bounded accepting trace and unique output.

The smoke cases exercise all three actual routes. These are individual
new blank-start routes, not yet a single serial totalized writer.
Missing syntax, bad-cell routing from blank, and the common routing
spine remain separate. No manuscript or PDF modifications.
