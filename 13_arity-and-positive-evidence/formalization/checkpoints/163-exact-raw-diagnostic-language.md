# Checkpoint 163: exact raw-input language at the logarithmic cap

Manuscript source `e6851d8f`. The bounded acceptance language of the
whole fixed binary verifier is now exact on every raw bit string.

- `blank_footer_read_cannot_accept` rules out an early acceptance
  in the actual blank-start footer reader. The deterministic
  workspace returns; the three field-reading instructions never
  directly accept.
- The outer links require a genuine footer return. In particular
  `validated_footer_rejects_missing_separators` rules out acceptance
  even through later linked phases when there are fewer than three
  zero separators.
- `validated_raw_exact` verifies every input, rejecting malformed
  syntax, dimensions, length, width or cell values. A valid encoding
  has the exact diagnostic acceptance predicate. It uses one fixed
  binary program and the explicit logarithmic cap.
- `validated_raw_short_exact` also bounds an actual accepting witness
  polynomially, by shortening its sequence of bounded configurations.
  `validated_fleischer_jack_input` links the printed DFA polarity to
  this complete *bounded* input language.
- Test instances cover zero, one and two separators, including the
  empty word. The earlier concrete cell and width tests still apply.

Not yet proved: a physical fence/truncation wrapper guaranteeing
space on every branch of the unrestricted machine, and a standard
write-only physical output transducer for the Fleischer–Jack map.
Neither the externally capped language nor its accepting path length
alone proves those operational claims.
