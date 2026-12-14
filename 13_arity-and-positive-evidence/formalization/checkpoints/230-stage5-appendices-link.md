# Checkpoint 230: connect the new Appendix A.3 and B.2 proof routes

The new Stage-5 A.3 bound from checkpoint 227 now supplies the
heavy-antichain premise for the actual shortest typed-yield proof
(A.4) and its local-group evidence application. It uses the same
ordinary rule-thickness and maximal right-side measures.

For B.2, `ratio_factor_eq_action` compares the local ratio with
the older action factor pointwise. It covers too-short blocks and
all long blocks, not just the length-(k+1) inputs that the moving
window actually uses. The existing finite signature is unchanged;
its congruence and the local-group criterion now invoke the ratio
proof directly. No implicit use of commutativity on Rees groups.
