# One-product representative proof

The current qualitative representative theorem now uses the same
single-product access to a marked occurrence as the manuscript.
It no longer depends on building the intermediate suffix-augmented
grammar to expose the aligned core.

## Verified

1. For a run starting with an empty buffer, fewer than \(\Delta\)
   consumed letters cannot emit a block. The proof tracks the old
   buffer length as credit and includes runs entering suffix mode.
2. The original reaching context is split into one left run, the
   occurrence run and one right run. The occurrence run consumes the
   raw yield \(w=w'y\), emits the blocks of \(w'\), then consumes the
   remainder \(y\) silently. Its exit state is the state reached by
   splitting the right run after \(y\), not an assumed empty buffer.
   The actual same product grammar therefore contains a reachable
   parse for this output.
3. Reconstructing the original word context keeps precisely the
   same \(y\) and the same exterior context. The transported short
   word has the same type and distribution. Both possible locations
   of the short suffix are covered: it can be the start of the right
   block spelling, or part of the literal tail.
4. The outside/minimal-ideal representative theorems now have
   explicit one-product cost functions. The label input to the
   sentinel proof is \(NQ^2\), and the thickness input is one
   \(\operatorname{sliceBound}(\Delta,\Delta,N,T)\).
   The qualitative polynomial classification uses these new bounds.

## Next

The exact sentinel exponent \(d_s\) still requires the logarithmic
scale estimate and improved record-count constants from the appendix.
Then combine it with quadratic normalization and the one-product
bounds, keeping the explicit type-dependent coefficients separate
from powers of the grammar-size budget. The certified word learner
still assumes the extensional Boolean membership interface.

Full build, 39 warning-as-error smoke files and full axiom audit;
see [the build log](degree-direct-slice-2026-12-12.log). The new smoke
check uses the same marked word in two contexts and exercises both
buffer and suffix exits. No manuscript or PDF changed.
