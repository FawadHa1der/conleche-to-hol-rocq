# V3 retained Python alias independent source review

Source723bfaff98e69a26868b438e960b925df6a47ed51a9cb2a2d91befb5a963ab4f
passes this narrow successor review with no identified source blocker. The entire
V2-to-V3 delta and design were read. Only RetainedSnapshot changes; all other29
definitions and every other module AST node remain identical. The sealed V1/V2
source packets, independent reviews, counterexamples and failed attempts remain
preserved. Full V6/auditor/V8 validators, memory/input domains and caps are unchanged.

The adapter recognizes only the fixed lexical python3 label and serves bytes only
from the already pinned canonical python3.12 entry. It requires the exact production
canonical digest, validates a supplied expected digest with primitive string type,
requires primitive bytes and rehashes the full retained canonical buffer. Bind
returns lexical/canonical labels after authentication. It does not record a lexical
read. Read/file/json/lines record the lexical digest in the shared observation map
only after canonical byte authentication and reject a conflicting prior observation.
The original canonical observation is retained too. Unchanged canonical accessors,
strict JSON and LF-only UTF-8 iteration remain in place.

No alias enters Memory.pins, buffers or inputs, and no command input map or receipt
is rewritten. Direct Memory and unchanged V8 Inputs still refuse the alias as an
input/access domain, even after a snapshot alias observation. There is no alias
discovery, general resolver, filesystem fallback or alternate interpreter. The
adapter's labels and observation entries authenticate supplied bytes only; actual
physical alias resolution, path identity and snapshot closure remain obligations
of root and the unchanged actual guard/outer. Source acceptance does not establish
that the actual alias resolves to the canonical executable.

The source mismatch is independently reproduced with fictional authenticated
buffers: the exact unchanged V6 native-input loop fails under V2 and succeeds under
V3. The independent fixture also executes the following unchanged receipt/policy
comparison. Rewriting the receipt map to the lexical alias or changing policy still
refuses, showing that the adapter preserves the canonical comparison rather than
relaxing it. The production digest is asserted before an explicitly documented
fixture-only digest rebinding, needed to test true hashes without reading an actual
interpreter binary. No production predicate is replaced.

All164 author alias regressions reproduced byte-for-byte, with only the output
destination redirected in a recorded source-copy adaptation. Twenty-two independent
cases passed on the first attempt: exact V6 loop/comparison, old-adapter refusal,
lexical/canonical observations, direct-domain refusal, expected-hash typing,
near-alias rejection, buffer rehashing, missing pins, conflicting observations and
whole-module conservation. Baseline V2 tests are carried through exact conservation
for unchanged code; a full historical boundary or prepare was not executed here.

This review rehashed28 source/control entries from the author's29-entry manifest.
It deliberately did not open boundary-selection-v2/attempt01/alias-counterexample-v1.json,
the root-supplied actual metadata witness. That descriptor remains an external root
binding, not an independently verified runtime witness. The author refusal report
was hashed as source-control evidence; its metadata reference map was not traversed.
No actual plan/receipt/capsule, interpreter/alias, archive/part/object, process,
resource, lock or toolchain operation was read or run. Root must still accept the
actual finite capture and full preparation, obtain final independent boundary
review and fresh absence, then perform exact one-shot guard/outer dispatch.

`source_review_passed=true`, `execution_authorization=false`,
`actual_boundary_validated=false`, `proof_acceptance=false`,
`full_port_complete=false`.
