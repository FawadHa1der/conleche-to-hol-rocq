# F9 pool fixture header-order correction V2

Independent source review found an error in the V1 checked-list fixture, not in
the three Rocq source statements: the fixture loaded header index zero (count)
before header index one (cursor), while both retained `vacB` and the literal
Rocq `scratchVacB` load cursor first. Empty headers therefore reported the wrong
first failure; one-word and complete headers also had the wrong read-event
order. V1's 249 passing checks remain a historical result for that incorrect
transcription and do not establish faithful header order.

All V1 files, all three theorem modules, all earlier source candidates, and the
peer witness are preserved unchanged. This additive correction changes only
the order of those two checked loads inside the model. A structural AST check
requires the entire corrected `checked_reset` function to equal V1 after that
single assignment swap. The empty-header expected failure changes to index one.

Regression checks now require cursor-before-count for every visited table on
all existing successful wrap fixtures and require no vacate-header events on
ordinary fixtures. An empty header fails immediately at index one; a one-word
header also fails there without first reading count; a two-word header with
zero iterations reads one then zero and performs no vacate store. The earlier
pool/access/lifetime checks remain in the corrected fixture.

The exact independent witness is
`evidence/name-promotion-f9-scratch-reset-pool-composition-independent-v1/header-order-witness-v1.json`,
SHA256 `1db31be27194f1598cceafe0aa3e2832b6108fc57b518fb6aa704c68c19b6e18`.
Its frozen helper, exact returned collection and freeze record are pinned by
this successor. The witness records three source-only guarded cases, no Rocq
source statement defect, and no actual compiler/kernel/interpreter operation.

This successor replaces only the V1 checked-fixture model and the corresponding
ordering assertions. It does not modify theorem premises, proof scripts,
the provisional source dependency plan or the earlier 309 local-law/slot model
checks. Those 309 cases are replayed separately. The independent source review
of the pool composition must consider V1 together with this correction.

No compiler, kernel, original artifact, generated extractor, actual proof job or
Git operation occurred. No new initial invariant or callback was added. The
full physical NameStores, twelve-clause NWF and persistent denotation remain
open; all compiled/proof acceptance flags and `full_port_complete` are false.
