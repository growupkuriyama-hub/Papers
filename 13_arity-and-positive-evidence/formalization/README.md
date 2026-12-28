# Paper 13 Lean formalization

**Current edition, `a5115ff` (28 December 2026, evening).**
[COVERAGE_DEC28_LITERAL.md](COVERAGE_DEC28_LITERAL.md) lists the entries that changed since `6478503d`
and their witnesses, with Section 3 in the printed form, the checked running text, and what is not checked.
See [checkpoint 329](checkpoints/329-literal-section-3.md) and
[checkpoint 330](checkpoints/330-remaining-items.md).
[Checkpoint 331](checkpoints/331-mix.md) adds Salvati's theorem that MIX has an MCFG of fan-out two.

**Edition of 28 December 2026: verified.**
[COVERAGE_DEC28.md](COVERAGE_DEC28.md) lists the witness and the scope for each of the
41 numbered entries at `6478503d`, and [checkpoint 328](checkpoints/328-dec28-printed-forms.md) the run.
Theorems 2.7 and 2.9 are checked for arbitrary trim MCFGs with possibly empty
components, and every numbered entry in the printed scope.
The paragraphs below describe the edition of 26 December.

The preceding verified target is the English and Japanese edition of 26 December 2026
at `074a65a2`. [COVERAGE_DEC26.md](COVERAGE_DEC26.md) lists the Lean witness
for each of its 40 numbered entries, further passages that are checked, and
what is not covered. The manuscript was renumbered on 27 December. The same
file lists the current numbers.
[Checkpoint 325](checkpoints/325-semantic-lock.md) adds the general proof
of semantic lock existence after Definition 2.5 and records the full build,
317 regression files and 2672 axiom queries. The preceding verification is
[checkpoint 324](checkpoints/324-dec26-complete-verification.md). The workflow
`.github/workflows/verify-13-lean.yml` repeats these checks on branches
named `13/lean-...` and by hand.

Earlier editions: [25 December](COVERAGE_DEC25.md)
([checkpoint 323](checkpoints/323-dec25-cut-records-and-paths.md)), [24 December](COVERAGE_DEC24.md)
([checkpoint 321](checkpoints/321-dec24-final-verification.md)), [19 December](COVERAGE_DEC19.md)
([checkpoint 320](checkpoints/320-dec19-final-verification.md)) and
[Stage 9](COVERAGE_STAGE9.md)
([checkpoint 311](checkpoints/311-stage9-final-verification.md)).

The first fully audited target was the [bilingual manuscript at `423ea732`](https://github.com/growupkuriyama-hub/Papers/tree/423ea732/13_arity-and-positive-evidence). The Stage-5 proof baseline is `b0f324b9`.

[Checkpoint 262](checkpoints/262-unconditional-proposition-9-2.md)
closes the last standard-model dependency. The named theorem
`P13.Diagnostics.ReachabilityDFA.proposition_9_2` has no
composition, preimage or DFA-hardness premises. See [COVERAGE.md](COVERAGE.md)
for the complete statement and proof correspondence.
[Checkpoint 263](checkpoints/263-final-bilingual-lean-verification.md)
records the fresh standalone build, 245 passing smoke files,
and all 2,571 named axiom checks.
The bilingual Stage-5 revision retains the numbered results and
changes some proofs and the rule-thickness algorithm. See
[checkpoint 221](checkpoints/221-stage5-telescoping-rule-cost.md)
for the exact scope and the new verified distance formula.
The shared executable comparison and its metering are checked in
[checkpoint 223](checkpoints/223-stage5-shared-excesses-and-budget.md).
The revised exchange, ordered batch, nested-window, and appendix proofs
are connected to the downstream evidence results in checkpoints 228–231.
[Checkpoint 240](checkpoints/240-physical-graph-dfa-writer.md)
checks the actual canonical graph-to-DFA writer from a blank binary
tape, extending the prepared output bit of checkpoint 232. The
implicit configuration-graph input and general logspace composition
are not certified by that result. [Checkpoint 241](checkpoints/241-graph-query-interface.md)
checks the complete prepared writer with a supplied, verified graph
reader, without requiring a physically materialized adjacency table.

[Checkpoint 235](checkpoints/235-paper-specific-proposition-9-2.md) connects the
actual logarithmic-space verifier and total DFA-emptiness reduction to the
printed complexity result, isolating the standard external premises.

[Checkpoint 238](checkpoints/238-short-changes-and-actual-replay.md)
checks the shared image comparison on actual parses and the revised
consecutive-diagonal replay, debit and shorter-half selection. The
proof checkpoint uses the bilingual source at `ed4ea097`.
[Checkpoint 239](checkpoints/239-diagonal-consecutive-closure.md)
connects that route to the diagonal representative and evidence bounds,
without changing the external complexity dependency of Proposition 9.2.

[Checkpoint 243](checkpoints/243-full-verification-baseline.md)
records the complete 219-file regression inventory and the 2,468-check
axiom audit of the proof package through checkpoint 242.
[Checkpoints 244–246](checkpoints/246-implicit-header-and-input-observation.md)
add physical powers, clock/state guards and unpacking, protected header
arithmetic, and an exact lookup of the original input symbol. These
were intermediate results leading to the completed implicit compiler below.
[Checkpoint 247](checkpoints/247-blank-implicit-graph-preparation.md)
completes the actual blank-start allocation, radix and header computation
for an arbitrary fixed source program, without an encoded graph input.
[Checkpoints 248–249](checkpoints/249-wide-source-step-and-repacking.md)
verify terminal rejection, protected state and bit operations, a chosen
physical update with both overrun branches, and exact successor encoding.
[Checkpoint 254](checkpoints/254-complete-physical-graph-record.md) closes
the actual implicit record query. [Checkpoint 255](checkpoints/255-blank-implicit-graph-nonacceptance-compiler.md)
links the complete DFA payload and footer to the blank-start writer on
the original input. The physical nonacceptance compiler is verified;
at that checkpoint the virtual-input composition and preimage
simulations remained. Both are now verified at checkpoint 262.
[Checkpoint 256](checkpoints/256-virtual-input-cursor-capacity.md)
verifies the exact cursor, prefix capacity, and downstream space bound
for replaying a deterministic output without saving it.
[Checkpoint 257](checkpoints/257-physical-virtual-cursor-cell.md)
implements the protected equality, bit latch and exact update on tape.
[Checkpoint 258](checkpoints/258-physical-virtual-end-markers.md)
implements the four-way input tag, including both end markers.
[Checkpoint 259](checkpoints/259-protected-physical-instructions.md)
connects the exact physical update of either saved machine.
[Checkpoint 260](checkpoints/260-exact-physical-virtual-input-feeder.md)
connects upstream reset and exact repeated execution to the virtual
input observation while leaving the downstream state intact.
[Checkpoint 261](checkpoints/261-verified-prepared-composition.md)
verifies the full downstream protocol on that prepared bank,
including acceptance, exact output, and the bound on every prefix.

Earlier checkpoints used the provisional source at `eba36a2d`; the
automaton-input proposition called 9.1 there is now 9.2.
The manuscript and PDFs are not modified by formalization. See
[COVERAGE.md](COVERAGE.md) for current theorem numbers and the statement
correspondence. No numbered claim remains open at the `423ea732` baseline.

The checkpoint descriptions below are a chronological record. Remarks there
that a component is open or external describe the state at that checkpoint;
checkpoint 262 closed the last of them.

## Reused proofs and current work

`P11/` is a byte-for-byte, local snapshot of the transitive Lean
imports from the frozen Paper 11 proof development. It is part of this
Lake package. The `P11` namespace is retained so existing proof terms
keep their names. It is not a cross-project import or a linked checkout.
The fixed-tape NL=coNL supplement is not in this snapshot.
See [provenance and integrity](snapshots/README.md).

The four evidence equivalences (Theorem 2.6) and the independent-test
classification (Theorem 2.7) are formalized for the actual counted good
MCFG presentations. The unrestricted one-hole word learner and the
unrestricted two-hole reduced learner have the stated polynomial evidence
bounds. Theorem 3.5, the full nonadjacency normalization (Lemma 2.5),
the Boolean decision (Theorem 8.2), and all numbered appendix results
are checked. The executable native membership query now has a
polynomial work bound at fixed fan-out and rank with an explicit
numbered rule roster. The fixed-cap ordinary and reduced operators also have verified
construction and membership budgets from raw data. The complete one-sided comparison and first-repeat prefix update
are also metered. The empty target has a verified zero-cost sample
and no infinite text ([checkpoint 151](checkpoints/151-empty-target-convention.md)).
The binary target and the total physical reduction on every raw source
input are verified; see [checkpoint 216](checkpoints/216-totalized-physical-raw-source-reduction.md).
DFA-emptiness hardness, closure under complement, reduction composition and
preimages, external at that stage, are now proved on the fixed binary
model ([checkpoint 262](checkpoints/262-unconditional-proposition-9-2.md)). Example 3.7 no longer assumes the CFL
pumping lemma: see [checkpoint 218](checkpoints/218-cfl-pumping-and-crossing-separation.md). Exact
statement coverage is tracked in [COVERAGE.md](COVERAGE.md). The
revised trim convention in PR #703 matches the verified hypotheses of
Lemma 2.4. [Checkpoint 217](checkpoints/217-exact-geometry-after-pruning.md)
checks exact rule thickness and preservation under pruning.
The automaton diagnostic now has explicit indexed membership and
positive-hardness constructions with logarithmic register bounds. The
forest cutoff is bridged to the cited height theorem, and nested positional
covers are checked. The regular-label compiler computes the exact
positive transition image. An original-input symbol can also be read by a concrete binary tape
routine. For explicit transition tables, the physical reader computes
both address products and preserves the other registers. The outer
physical controller was completed in later checkpoints. See
[checkpoint 98](checkpoints/98-bounded-table-bit-queries.md) and
[checkpoint 101](checkpoints/101-exact-width-cutoff.md), which independently
verifies the exact stated forest-based numerical cutoff for every
finite type semigroup. [Checkpoint 105](checkpoints/105-prepared-physical-tick.md)
checks one linked successful transition on prepared banks, from the
work-bit update through the two recorded head moves. [Checkpoint 106](checkpoints/106-checked-tick-and-blank-length-bank.md)
adds exact source-head boundary exits and a blank-start initializer for
an ALU-compatible input-length bank. [Checkpoint 107](checkpoints/107-callable-bank-and-rank.md)
checks the first return at register entry and an exact physical mixed-radix
repacker. [Checkpoint 108](checkpoints/108-physical-observed-dispatch.md)
connects the two actual source-tape observations to instruction selection,
and records an Exchange edge case in the later manuscript. [Checkpoint 109](checkpoints/109-real-prepared-source-successor.md) verifies
one real prepared source successor and protected target-field comparisons.
[Checkpoint 110](checkpoints/110-ordinal-decode-wide-bit.md) verifies active
and terminal ordinal decoding and observation on a selected sub-bank.
[Checkpoint 111](checkpoints/111-physical-table-cell-and-pair.md) adds the
literal table-cell query and a reusable physical pair transition.
[Checkpoint 112](checkpoints/112-physical-alphabet-scan.md) adds an
actual bounded binary-tape scan of the concrete pair-transition predicate
over all remaining letters, together with exact mathematical
mixed-radix field inversion for diagnostic vertex ordinals.
[Checkpoint 113](checkpoints/113-physical-edge-guards.md) expresses
all structural edge guards as fixed nondestructive physical tests on
prepared fields. It also verifies a reusable composition rule for
aligned bank calls and serial divisions. [Checkpoint 114](checkpoints/114-raw-diagnostic-pair-decode.md)
adds actual unpacking for two running diagnostic ordinals on the same
tape and a physical guard tree that dispatches the running-to-running
case to a supplied leaf routine. [Checkpoint 115](checkpoints/115-raw-running-edge-oracle.md)
joins those pieces into an actual running-to-running edge oracle
on raw ordinals. It publishes its answer to a caller register and
returns both heads to their callable positions. [Checkpoint 116](checkpoints/116-complete-prepared-edge-oracle.md)
adds the reserved start and accept cases to one prepared raw edge
oracle and gives a direct bounded binary-tape proof of the result.
Each abstract counting-controller step asks at most one such query.
[Checkpoint 117](checkpoints/117-counting-local-physical-calls.md)
connects the oracle to protected counting registers, a selected
walk move with an exact positive-fuel decrement, and arbitrary
nondeterministic caller continuation.
[Checkpoint 118](checkpoints/118-exact-physical-countdown.md) verifies
the entire prepared countdown walk on the compiled binary tape.
It gives equivalence for arbitrary low-level choices and charges a
successful witness by three local calls per move and two final tests.
[Checkpoint 119](checkpoints/119-returning-walk.md) exposes a callable
return instead of a global accept, keeps the actual final bank and head
positions available to a caller, and gives a charged binary return trace.
[Checkpoint 120](checkpoints/120-survey-blocks.md) composes the
caller-register frame over any successful returning walk, packages
it as a survey block, and verifies exact survey counter arithmetic.
[Checkpoint 121](checkpoints/121-physical-count-only-survey.md) proves
the complete prepared count-only ordinal scan on the actual binary tape.
It verifies a claimed count, not yet the exact layer size.
[Checkpoint 122](checkpoints/122-survey-hit-transfer.md) verifies both
local hit tests, the conditional flag store, and the exact transfer
to the continuing scan. [Checkpoint 123](checkpoints/123-flagged-return-bank.md)
keeps the actual final tape in the continuation and verifies the final
nondestructive count check and return. [Checkpoint 124](checkpoints/124-complete-flagged-scan.md)
verifies the whole prepared flagged scan, with an exact physical return
bit from a certified prior layer count. [Checkpoint 126](checkpoints/126-universal-outer-survey-frame.md)
also verifies the outer register frame and valid bit encoding for
every bounded successful return. [Checkpoint 127](checkpoints/127-physical-round-callback.md)
adds the actual round dispatcher and verifies its reset and survey call.
[Checkpoint 129](checkpoints/129-full-prepared-counting-round.md) verifies
the entire prepared round returning the next layer cardinality, given
the exact previous one. [Checkpoint 130](checkpoints/130-universal-counting-round-return.md)
recovers the exact count, aligned return and caller frame on every bounded
return. [Checkpoint 131](checkpoints/131-fixed-prepared-depth-loop.md)
verifies the entire fixed compiled verifier on a prepared tape, including
the sink check and equivalence to the table condition. [Checkpoint 132](checkpoints/132-short-physical-witness-and-zero-row.md)
proves a polynomial shortest accepting witness bound on the actual
binary tape and verifies one step of bank widening. Blank initialization
and whole-machine closure were still open at that checkpoint. [Checkpoint 133](checkpoints/133-stage4-alignment-and-fleischer-jack.md)
maps the stage-4 numbering and verifies the new Fleischer–Jack DFA table
reduction used in Proposition 9.2. [Checkpoint 134](checkpoints/134-positive-binary-and-blank-prefix.md)
verifies Lemma 7.6 on the final positive trimmed grammar and connects the
blank input length program to a fixed zero-padding block. [Checkpoint 135](checkpoints/135-physical-fence-and-original-row-mark.md)
verifies the bounded append across a scratch fence and the actual
mark-one-row scan, which form the two variable-padding subroutines.
[Checkpoint 136](checkpoints/136-input-dependent-blank-width.md)
joins them into a single blank-start machine with exactly the
input-dependent width, at a temporary fenced exit. [Checkpoint 137](checkpoints/137-aligned-blank-workspace-and-footer-format.md)
restores a clean aligned bank from the blank start and specifies
the validated dimension footer, leaving payload addresses unchanged.
[Checkpoint 138](checkpoints/138-physical-blank-start-footer-read.md)
joins the blank workspace to three actual dimension scans. [Checkpoint 139](checkpoints/139-physical-table-length-arithmetic.md)
connects actual multiplication and comparison to the blank-start reader,
checking the payload-length identity. [Checkpoint 140](checkpoints/140-blank-prepared-numeric-bank.md)
sets every numeric register of the prepared verifier from the blank
start on well-shaped positive tables. [Checkpoint 141](checkpoints/141-physical-payload-prefix.md)
allows a real cell query on that prefix without treating the footer
as table data. The rest of the oracle and counting handoff, and
arbitrary malformed-input checks, were still open at that checkpoint. [Checkpoint 142](checkpoints/142-physical-prefix-alphabet-scan.md)
verifies the actual callable one-letter comparison and full alphabet
scan on the prefix, retaining the original cost bound and head returns.
[Checkpoint 143](checkpoints/143-physical-prefix-edge-and-rewind.md)
verifies the entire local binary edge query on that actual input and
joins the blank-start initializer to a physical rewind.
[Checkpoint 144](checkpoints/144-prefix-countdown-tick.md) checks one
physical countdown tick on that same input.
[Checkpoint 145](checkpoints/145-prefix-returning-walk.md) verifies the
whole bounded returning walk on the prefix, including the preserved
caller columns and the survey-call contract.
[Checkpoint 146](checkpoints/146-prefix-flagged-survey.md) connects
both modes of the flagged ordinal survey on that input.
[Checkpoint 147](checkpoints/147-prefix-counting-depth-loop.md)
verifies every prepared round and the final sink test on that input.
[Checkpoint 148](checkpoints/148-blank-footer-diagnostic.md) links
blank start to that verifier on the same input and proves a polynomial
accepting witness for canonical tables. Arbitrary malformed-input
rejection and the physical output transducer were still open at that checkpoint.
[Checkpoint 149](checkpoints/149-footer-validation-components.md)
checks the exact representation predicate, the real blank-start shape
verdict and the real strict range comparison for a selected cell.
[Checkpoint 150](checkpoints/150-fleischer-jack-emitted-bits.md)
checks local bits of the printed reduction, its register and output
length bounds, and the bounded-work-tape acceptance bridge.
[Checkpoint 152](checkpoints/152-footer-field-syntax.md) verifies
that an individual physical unary field rejects a missing separator
on arbitrary input. [Checkpoint 153](checkpoints/153-blank-footer-syntax.md)
connects all three fields and proves exact syntax recognition from
a blank tape. [Checkpoint 154](checkpoints/154-physical-shape-guarded-handoff.md)
checks the physical shape guard at the continuation boundary.
[Checkpoint 155](checkpoints/155-shape-gated-full-diagnostic.md)
places that guard in front of the actual counting program.
[Checkpoint 156](checkpoints/156-physical-positive-dimensions.md)
checks the real three-column positivity test on an aligned bank.
[Checkpoint 157](checkpoints/157-positive-shape-gated-full-diagnostic.md)
puts those three checks in the actual diagnostic, preserving its
correctness on represented tables. [Checkpoint 158](checkpoints/158-prepared-bank-bit-length.md)
checks an actual prepared-register bit-length routine for use in the
width gate. [Checkpoint 159](checkpoints/159-prepared-footer-width-gate.md)
checks both width inequalities on a positive prepared bank, including
a genuine rejecting arm.
[Checkpoint 160](checkpoints/160-blank-footer-width-validation.md)
places both width bounds in the full blank-start diagnostic.
[Checkpoint 161](checkpoints/161-streaming-cell-range-sweep.md)
checks the physical loop scanning all literal cells in order, with no
per-cell seek. [Checkpoint 162](checkpoints/162-blank-footer-cell-validation.md)
connects it to the blank-start verifier: its bounded acceptance is
exact on every delimited input without any promise on cell values.
[Checkpoint 163](checkpoints/163-exact-raw-diagnostic-language.md)
proves exact bounded acceptance on every raw input, including missing
separators, and a polynomial accepting-witness bound.
[Checkpoint 164](checkpoints/164-physical-work-fence.md) verifies
physical truncation at an installed fence on all binary prefixes.
[Checkpoint 165](checkpoints/165-physical-fence-installation.md)
installs it at the actual right boundary of a packed bank, restoring
both heads. [Checkpoint 166](checkpoints/166-open-allocator-and-forced-prefix.md)
verifies compiled first exit on the open track and the deterministic
prefix interface for finishing the blank-start linkage.
[Checkpoint 167](checkpoints/167-blank-standard-diagnostic-machine.md)
connects the parts into one fixed unrestricted binary diagnostic,
with exact acceptance and a logarithmic bound on every prefix.
[Checkpoint 168](checkpoints/168-fleischer-jack-source-reads.md)
checks the two physical read calls on one concrete DFA encoding.
[Checkpoint 170](checkpoints/170-fleischer-jack-numeric-stream.md)
gives exact numerical input addresses, emitted cell values and the
complete encoded output schedule.
[Checkpoint 171](checkpoints/171-physical-write-only-output.md) verifies
the compiled write-only output channel, including partial packets.
[Checkpoint 172](checkpoints/172-physical-addressed-bit-output.md)
executes the actual indexed bit read and writes precisely that bit.
[Checkpoint 173](checkpoints/173-fleischer-jack-blank-source-header.md)
reads all four DFA source fields via a true blank-start allocator.
[Checkpoint 174](checkpoints/174-fleischer-jack-addressed-reads.md)
combines the physical source-address plan with the literal reads.
[Checkpoint 175](checkpoints/175-physical-unary-footer.md)
streams one unary footer field on the physical write-only machine.
[Checkpoint 176](checkpoints/176-physical-stream-handoffs.md)
puts the streamed word and exact first exit on the same physical trace.
[Checkpoint 177](checkpoints/177-physical-linked-writers.md)
links two first-exit writers with no output at the switch.
[Checkpoint 178](checkpoints/178-physical-three-field-footer.md)
streams all three arbitrary footer fields on one prepared bank.
[Checkpoint 179](checkpoints/179-physical-pack-output-cell.md)
physically packs each selected output-cell code.
[Checkpoint 180](checkpoints/180-physical-write-only-restart.md)
proves the exact generic first-exit writer iteration contract.
[Checkpoint 181](checkpoints/181-physical-payload-index.md)
decodes the row, label and bit of each payload address on tape.
[Checkpoint 182](checkpoints/182-physical-source-job-fields.md)
reads the source-state and source-letter/layer fields by tape operations.
[Checkpoint 183](checkpoints/183-physical-source-job-routing.md)
routes the exact source job on the bank and preserves the whole tape at the guard.
[Checkpoint 184](checkpoints/184-physical-reentrant-source-reads.md)
turns both source DFA reads into re-entrant aligned calls.
[Checkpoint 185](checkpoints/185-physical-output-dimensions.md)
physically prepares the output dimensions, width and reset guards.
[Checkpoint 186](checkpoints/186-physical-guarded-cell-execution.md)
selects, queries and packs the exact output cell by physical runs.
[Checkpoint 187](checkpoints/187-physical-complete-payload-bit.md)
runs the complete physical one-bit payload subroutine on an initialized bank.
[Checkpoint 188](checkpoints/188-physical-payload-loop.md)
streams the complete prepared matrix payload with real physical restarts.
[Checkpoint 189](checkpoints/189-physical-blank-table-output.md)
computes the full table plus footer from a genuinely blank tape on canonical DFA inputs.
[Checkpoint 190](checkpoints/190-standard-physical-fj-reduction.md) closes the actual binary
source, resources and target polarity on canonical DFA encodings
with nonempty alphabet, including an accepting initial state.


[Checkpoint 191](checkpoints/191-geometry-of-addressed-nodes.md)
verifies the new interval geometry, rule letter cost and common contexts
under the required label productivity, recording the printed trim gap.
[Checkpoint 192](checkpoints/192-exact-pruning-for-geometry.md) provides an
exact pruning remedy, with language and rule thickness preserved.

[Checkpoint 193](checkpoints/193-crossing-components-example.md)
checks the crossing grammar, its all-arity support typing, and the
combinatorial pumping contradiction.

[Checkpoint 194](checkpoints/194-quantitative-forms.md) connects the quantitative
clauses to the actual fixed-rank update and length-preserving representative procedure.

[Checkpoint 195](checkpoints/195-source-validation-spec.md) precisely characterizes canonical
DFA encodings by an executable functional validator; physical validation is not yet linked.

[Checkpoint 196](checkpoints/196-numbered-examples.md) verifies the remaining numbered
examples: test direction, two occurrences, and short rule witnesses with one long typed yield.

[Checkpoint 197](checkpoints/197-physical-raw-source-header.md) links the actual blank-start
source header loader to the raw parser, even when parsed fields are numerically invalid.

[Checkpoint 198](checkpoints/198-exact-physical-raw-source-syntax.md) proves the converse: any
actual four-field return needs four distinct input zeros, so malformed syntax cannot return.

[Checkpoint 199](checkpoints/199-physical-source-payload-arithmetic.md) computes both
source payload lengths in a bounded physical bank while keeping the start and dimensions.

[Checkpoint 200](checkpoints/200-linked-raw-source-shape.md) links the arithmetic to
the actual blank-start source header and preserves its payload position and initialized frame.

[Checkpoint 201](checkpoints/201-physical-source-length-verdict.md) physically compares
the full expected raw length with the input length, for both passing and failing payload shapes.

[Checkpoint 202](checkpoints/202-physical-source-range-checks.md) verifies the source
domain guard and the physical sweep of the transition prefix, excluding the final flags.

[Checkpoint 203](checkpoints/203-physical-exact-source-width.md) checks the exact
source bit width, including the one-state floor, and restores the cell sweep scratch columns.

[Checkpoint 204](checkpoints/204-exact-binary-source-validator.md) proves the exact
acceptance language of the bound-limited physical source validator on arbitrary raw bit strings.

[Checkpoint 205](checkpoints/205-unrestricted-physical-source-validator.md) implements
the same raw validator as an unrestricted binary recognizer with all-branch logarithmic space.

[Checkpoint 206](checkpoints/206-physical-negative-fallback-writer.md) builds the actual
write-only constant negative target for the malformed-input branch.

[Checkpoint 207](checkpoints/207-physical-wrong-length-output-routing.md) routes a real
wrong-length verdict to that fixed output from the blank source machine.

[Checkpoint 208](checkpoints/208-physical-canonical-writer-continuation.md) runs the
canonical table writer directly from a prepared header bank without repeating allocation.

[Checkpoint 209](checkpoints/209-validated-header-to-canonical-call.md) verifies that
the actual validator calls the canonical writer on its correctly preserved header bank.

[Checkpoint 210](checkpoints/210-prepared-numeric-fallback-writers.md) routes prepared
width, strict range and transition-sweep failures to the actual fixed negative output.

[Checkpoint 211](checkpoints/211-canonical-stream-through-physical-router.md) gives the
exact canonical and wrong-length output paths of the same real binary shape router.

[Checkpoint 212](checkpoints/212-blank-raw-numeric-fallback-output.md) links the real
blank-start shape loader to the wrong-width, bad-start and empty-alphabet writers.

[Checkpoint 213](checkpoints/213-blank-raw-bad-cell-output.md) routes a raw illegal
transition through the actual initialized transition sweep to the fixed negative output.

[Checkpoint 214](checkpoints/214-serial-physical-source-domain-router.md) serializes
length, start and alphabet into a single physical writer that also emits the canonical target.

[Checkpoint 215](checkpoints/215-one-physical-writer-for-all-parsed-sources.md) adds
exact width and the transition scan to the same fixed physical writer, covering every parsed source.

## Build and audit

From this directory with Lean (Elan) and Git installed:

```sh
lake exe cache get    # optional mathlib cache for a fresh checkout
sh check.sh
```

The toolchain and mathlib are pinned in `lean-toolchain` and
`lake-manifest.json`. No sibling paper directory is required. The audit reports
standard Lean axioms and rejects `sorryAx`; the smoke tests complement the proofs.

See [the starting checkpoint](checkpoints/01-start.md) [the two growth interfaces](checkpoints/02-growth.md), [lexicographic normalization](checkpoints/03-lexicographic.md), [the bounded regular codomain](checkpoints/04-bounded-regular.md), [executable move search](checkpoints/05-move-search.md), [the verified cut selector and move oracle](checkpoints/06-selected-move.md), [the prefix-table state bound](checkpoints/07-prefix-fuel.md), and [the standalone source migration](checkpoints/08-standalone.md).
