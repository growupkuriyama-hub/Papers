# 47. Actual guarded displays and the exchange upper count

Only Paper 13's Lean formalization was changed.

- A display plan holds actual independent changes of successive
  guarded sites and the gaps from the same original parse.
  DisplayPlan.segment concatenates any consecutive range
  and gives its exact displayed word.
- plan_of_guarded_group realizes the plan from a sorted list
  of guarded frames and a common replacement parse. Shortening
  a gap never changes the source coordinates of the later sites.
- ranked_guarded_display selects every ordered quota-size subset,
  supplies actual gap changes and gives the bound
  r·(|z|+H₀). Every prefix ending at a chosen site is an attainable
  change on an aligned interval: its rank is bounded below by the
  larger window minimum, and above by the rank of its last z.
  For each pair of sites the subdisplay and the factor retaining
  the old copies before the final z have the same accepting
  exterior, including a real context above the source subtree.
- guarded_group_bound applies all three hypotheses of the exchange
  lemma and gives its precise upper count. It does not assume a
  bound on the number of sites.

Next: lift the existing round-and-buffer site selection to a
subtree in an arbitrary successful tree using its reaching
context. Place B full copies strictly inside one selected node;
restrict an actual inner window change to that subtree and
splice in its shortened flanks with the unchanged guards.
Compare its rank and size with those assumed for the common z
above, then confront the upper count with the site lower count.
