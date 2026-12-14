# Checkpoint 142: callable alphabet scan on the footer tape

Manuscript source `606e14b5`, Proposition 9.2 (partial).

- The checked prefix interface now covers physical address arithmetic,
  repeatable register setup, two state lookups for the same letter, the
  equality tests, and one counted scan trial. These are the old programs;
  the old raw theorems are specializations of the generalized proofs.
- `pair_match_prefix_first` and `try_letter_prefix_first` retain the
  exact physical return cursor after reading the second table cell.
  `alphabet_scan_prefix_framed` uses this fact inductively: every scan
  return is at most the raw length plus one, regardless of the suffix's
  physical length. Exhaustion, success and unsuccessful retries all
  respect the original scan debit and frame.
- `bool_query_return_at` charges the actual rewind distance, not the
  physical input length. The old coarse bound follows by weakening.
  In particular, on a larger physical input the proven raw scan debit
  still applies. `letter_oracle_prefix_first` and
  `scan_oracle_prefix_first` write the exact Boolean result to the
  caller's column and return both heads to their call positions.
- Two real scan regressions exercise a miss followed by a hit and all
  letters exhausted, with a negative control and both head returns.
- Not yet checked end-to-end: use these two actual prefix call contracts
  in `PhysicalPreparedTableOracle`'s guard-selected call, then
  `PhysicalRunningEdgeOracle`, `PhysicalRunningEdgeFromRaw`,
  `PhysicalTerminalEdgeOracle`, `PhysicalRawEdgeOracle` and the
  bounded continuation/counting proof. Connect the blank initializer
  with a physical rewind, and distinguish represented-table inputs
  from arbitrary malformed inputs. The manuscript and PDF are unchanged.
