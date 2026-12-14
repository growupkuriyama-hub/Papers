# Checkpoint 192: remove unused declared labels before the geometry lemma

Source `86e202a2`. No manuscript changes.

The printed rule-only trim does not assert that each declared
label appears. For any nonempty rule-trim presentation, the
existing successful-use trim is now proved to delete exactly the
ruleless declared labels and to retain every legal rule (in its
renamed form). The resulting grammar is both rule-trim and
label-trim and stays good, produces exactly the same language,
and does not increase size. The marked rule-weight bound is
preserved **in both directions**, for every numerical threshold,
using an explicit tree projection that preserves marked rule uses.
Thus the geometry argument can either add label trim explicitly
or prune first and state it for the retained labels. This does not
assert the false unpruned statement.

The smoke test uses the earlier unused-label counterexample and
checks that the unused name is eliminated without changing its
language.
