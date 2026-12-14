# Checkpoint 196: remaining numbered examples

All three examples are checked against manuscript source `86e202a2`.

- Example 3.4 uses literal distinct unmarked names and one marker. The
  positive presence test exposes no idempotent; the negative test
  exposes the identity and fails its commutative-fibre condition.
  The one-hole growth conclusion switches even with one common
  substitution typing.
- Example 3.6 instantiates the two-occurrence loop transfer with the
  actual spelling `pabaq`, a free middle word (including empty), and
  the trivial typing. The checked statement quantifies over all two-hole
  substitutable languages and all outer contexts.
- Example 7.5 gives the literal positive binary grammar. The start
  language is exactly all positive words, hence satisfies all positive
  arities of substitution. Every rule occurs at a known hole in a
  successful derivation of length at most `n+2`. The only unmarked
  yield at `X_n` is `a^(2^n)`; `a` has the same type and the same
  semantic distribution in the target, but is not claimed to be
  an (X_n)-yield.

Example 3.7 was verified earlier at checkpoint 193, conditional only on
the classical external context-free pumping lemma for the separation.
The current changes are formalization-only; the source and PDF are
unchanged.
