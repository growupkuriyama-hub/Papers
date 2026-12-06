# García–López–Vázquez de Parga (2012) and characteristic data

Primary author manuscript [UPV repository](https://riunet.upv.es/bitstreams/17f24b80-a181-4e4f-af65-43d83f8d220d/download), journal TCS 448, 41–46, DOI 10.1016/j.tcs.2012.04.042. Checked the abstract, §1, §§2–3 including Theorem 3 and its proof, and §4; identify by section/theorem because the repository pagination is prepublication.

| Aspect | In the source | Relation to 09 |
|---|---|---|
| Characteristic data | Positive and negative labeled finite training sets, stable output under more data | Our robust witness is a positive set (with a fixed MQ oracle), requires semantic equality for every arrival order and history; the one-update-grace variant remedies this particular dynamic guard. |
| What is ordered | Promotion and merging of DFA states of the initial prefix-tree machine; the result assumes data-independent promotion | Distinct from the chronology of stream arrivals and candidate exposure at resets; no implication for the KY2017 gates. |
| Resource and result | Theorem 3 gives a sufficient condition for polynomial characteristic data in minimal DFA size; characteristic construction uses state access and distinguishing suffixes | Our folded upper uses related classical state access, not a new observation-table primitive. Our lower concerns positive words with fixed alphabet/linear size in a much smaller CFG-description parameter, plus matched-access output comparison and post-reset timing. |
| Old negative result | §1 describes a data-driven state-order counterexample from de la Higuera–Oncina–Vidal (ICGI 1996) | Credit the relation; primary 1996 proof still to be read before treating its exact quantifiers as independently verified. |

This rules out selling order-sensitive characteristic evidence or table-based state access as new in isolation. It does not establish global priority of the order-robust CFG separation.
