# Round 3 code

| file | purpose | how to run | output |
|---|---|---|---|
| exp_dsl.py | exhaustive MDL over locate-rule DSLs (DSL_dom, DSL_seq), conditions C1–C7 | `python3 exp_dsl.py` | exp_dsl_output.txt |
| data_audit.py | UD-English-CHILDES counts (Q_STRICT, DECISIVE_STRICT, PRE_ADVCL_NOTAG, ...) with Wilson intervals, dedup by sent_id | `python3 data_audit.py <silver_dir> silver` / `python3 data_audit.py <gold_dir> gold` | data_audit_silver_output.txt, data_audit_gold_output.txt |
| comp_audit.py | condition (b): AUX inside a later clausal dependent (v6 any AUX, v7 finite AUX) | `python3 comp_audit.py <silver_dir>` | comp_audit_output.txt |
| tag_audit.py | tag questions whose subject contains an AUX (parser) | `python3 tag_audit.py <silver_dir>` | tag_audit_output.txt |
| recall_scan.py | regex recall check for decisive questions missed by the parser | `python3 recall_scan.py <silver_dir>` | recall_scan_output.txt, recall_candidates.txt |
| (none) | narrow interactive search | not saved as a script | recall_narrow_output.txt |

Data (not included; CC BY-SA 4.0): UniversalDependencies/UD_English-CHILDES dev 9735fe4; xiulinyang UD-CHILDES silver c313f5f.
All outputs were re-generated in this session and are byte-identical to the committed files (except recall_narrow_output.txt).
Parses are used only for the researcher's counting; the learners in exp_dsl.py see the synthetic grammar's parse trees (see 04).
