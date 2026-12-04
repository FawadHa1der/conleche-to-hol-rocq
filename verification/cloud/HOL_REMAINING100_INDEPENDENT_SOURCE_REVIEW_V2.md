# Independent review of remaining100 parser correction V2

The narrowly corrected V2 passes this independent source and fictional-fixture
review. No blocking finding remains from the two V1 parser defects, and no new
blocking finding was observed. This is a source-review result only: V2 remains
unexecuted by this reviewer, `ready=false`, `authorized=false`,
`proof_acceptance=false`, and `full_port_complete=false`. Root disposition and
any separately scheduled actual run remain distinct steps.

Reviewed V2 delivery: `dc2ab9cc6e96a8d688d44b0d674a79f8b0f4ca1f2fce8e25ea630100c58c509f`.
Freeze: `551d8a769aa925f698f2d5116f448217e666a0b14799f61793ef5ab935be6129`.
Producer: `572038866784027b717091ae66103c4bde36f55113b48d0e8606e5df9665b93d`.
Completed auditor: `b0b0abf5efe0f696f7e8c29f47e772e68cf1ba1b528a61229f82fb576caf316f`.
Plan: `d0d6e83a47c761ca4a45a6f505fdf665643a3870c4a0b1a56f47788dafe3ffd1`.

The V1 rejected review `f2aa686526eb29f921e4ee152678ad919e4f389470a9c7bb5a7ce15a009c56f1`
and preserved manifest `d6f3153b934d15b0ecb97199c585b229689f4cc7036ce90a70dbaa04af4e67c0`
remain unchanged. No V1 source, counterexample or historical record was repaired.

## Correction checked in source

`Snapshot.json` now uses one strict decoder, also used for each raw sample
line. Its object-pairs hook rejects repeated decoded keys, including nested
objects and escaped spellings of an existing key. Its constant hook rejects
NaN and either Infinity, and its float parser rejects exponent overflow to a
nonfinite value. This check applies even to unused nested fields. Ordinary
finite floating-point elapsed/sampling values remain representable.

Request and receipt schema must be primitive integer 1. A successful receipt
exit must be primitive integer 0. Both proof-scope flags must be literal JSON
false in both records; integer zero and floating zero are rejected. Integer
policy fields use the existing strict natural-number predicate, and the exact
0.1 sampling interval remains a finite JSON float. Type-preserving structural
comparisons now cover shared request/receipt fields, initial/final metadata and
the recorded ledger. The correction does not rely on Python's `False == 0` or
`1 == 1.0` behavior.

The full producer, completed auditor, snapshot/evidence helpers, relevant
reconstruction documents, tests and unified V1/V2 changes were inspected.
Independent AST comparison confirms every pre-existing snapshot function
except `json` is unchanged, including prebyte identity/special-node checks,
nonblocking no-follow regular-file opens, fresh terminal content checks, alias
checks and the final complete membership/type traversal. Resource arithmetic
and process-identity predicates are unchanged. The resource-sample verifier
changes only its decoder call. The producer is byte-identical after version
names and plan-hash normalization. The auditor's pure import closure still
imports no producer, subprocess module, command runner or `hol_evidence`.

## Unchanged proof and execution contract

The independent source check rederived the 100 selected source identities and
516 exact printed-name/source-owner/conclusion bindings using the unchanged
contract and original historical exporters. The source text still totals
7,198 lines and the final ten export names remain unqualified. All three ML
controls, namespace opens, mathematical/recipe contract, exact export set and
178 repository contract pins match. The V1 mathematical source inspection is
carried forward by exact hashes; this correction review does not claim a new
HOL proof replay or independently reprove the 100 source files.

The exact recipe was independently rebuilt from the pure contract and equals
the V2 plan: 103 fresh compiles, one link, one object-information command and
one replay. Every command has the same exact `env -i` environment and selected
underlying tool; the old linked objects precede the 103-object suffix.
Normalizing only the new build directory makes all 106 command records equal
to V1. The new paths are `hol-linux-remaining100-v2` and
`hol-linux-remaining100-evidence-v2`; this review did not inspect those paths.
No old mathematical CMI/CMO reuse was introduced.

The resource proposal is unchanged: 90 seconds per compile/link, 30 seconds
for object information, 1,200 seconds for replay, 1 GiB sampled group RSS and
7 GiB reserve. There is no new retry, relaxed policy, sufficient-memory claim,
or new interpreter observation. The six interpreter identities are consumed
as frozen metadata; current system executable bytes were not read.

## Independent fictional regressions

The guarded suite passed **161 tests: 70 author tests plus 91 additional
independent cases, with zero failures and zero errors**. Additional cases reuse
the author's isolated fake fixture builders but supply independent mutations
and rejection checks against the real V2 verifier. All 1,672 combined V1 and
V2 source/evidence pins were rehashed before and after and remained unchanged.

The six original primary cases and five additional V1 cases are rejected:
boolean/float runner schema and exit aliases; duplicate request schema,
receipt exit, sample elapsed, admission availability and final-memory
availability keys; and both full fictional completed-auditor acceptances.
The independent suite additionally covers:

- Deep escaped-key duplicates, NaN, both Infinities and positive/negative
  exponent overflow in requests, receipts, admission, final memory and
  samples. Decoder-specific rejection messages ensure these failures arise
  from strict decoding rather than merely rejecting an extra field.
- A valid first sample followed by a malformed second line, including
  duplicate keys, escaped duplicates, NaN and exponent overflow.
- Request-only, receipt-only and paired schema/scope/policy substitutions,
  plus child rusage, summary resource and process identity numeric aliases.
- Full completed fixtures with a malformed last-command sample, a nested
  ledger numeric alias, and an initial-boundary scope alias.
- Late changes to request, receipt, admission, final-memory and sample bytes
  after the last parser callback; same-byte inode replacement, alias
  substitution and an unknown raw-evidence member at that point.
- Content changes, alias retargeting and unknown fictional prefix membership
  introduced at the terminal identity-pass callback, plus dangling-alias
  refusal before byte-open.

Full completed fixtures replace source/predecessor/recipe trust inputs with
explicit fictional callbacks. The real receipt/resource checker, theorem-log
parser, completed-auditor composition and terminal observer execute on
temporary files. Separate source checks verify the actual frozen recipe and
source contract. None of these fictional fixtures is runtime or proof evidence.

## Retained limits

No compiler, HOL, kernel, native command, proof lock, actual build/prefix/object
or native output, or current system executable was read or executed. Process
and lock calls were guarded; all native/prefix/build and system-executable byte
access was forbidden in the test drivers. Only new review evidence was written.

Snapshot checks remain finite observations, with the documented lack of
atomicity against a concurrent writer that changes and restores data between
observations. An actual launch still needs its real admitted serial execution,
followed by the independent completed audit and root acceptance. Prospective
mathematical prefix 342 is conditional; historical registry 446, stage2,
cross-system correspondence and full-port completion remain unaccepted.
