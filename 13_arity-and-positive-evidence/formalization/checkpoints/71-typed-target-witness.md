# Checkpoint 71: true target name choices and whole-tree replay

Manuscript source: eba36a2d71f91c1d87789194d2d67562c5e8165f.
Base: 5f798cf1cf38f129cb372629e7c481b12d370772 (#549).

* A rule of the actual target grammar is transported to finite fan-out sorts.
  The input and output casts commute with the actual operation evaluation.
* For every realized nonterminal/type-vector label, there is a single family of
  short names with a common short exterior for each old nonterminal. A name
  need not be derivable there; every actual tree with the vector is typed
  distribution-equivalent. The count is at most |N| times |S|^f.
* The mother's test word obtained from the children's short names is in the
  target: replacing all children preserves the distribution, including when
  their components cross. Root name witnesses belong to the language by
  the identity exterior.
* Once the actual words are present, the ordinary finite candidate search
  contains the checked names and rules, and whole native derivations are
  replayed by induction. The positive language inclusion uses the actual
  fresh hypothesis start. This is not a semantic-output transfer alone.
* Next: construct a finite image sample indexed by realized type vectors and
  counted rule/child-type records, then prove its size and existence of
  characteristic samples for Proposition 7.3. For Proposition 7.5, translate a
  sparse target and normalize the test inventory; aggregate time is separate.

Targeted warning-as-error build and smoke pass. Full standalone smoke and
axiom audit required before merging. No manuscript, PDF or vendored changes.
