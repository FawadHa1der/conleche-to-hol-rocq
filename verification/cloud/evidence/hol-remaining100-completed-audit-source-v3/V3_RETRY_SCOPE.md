# V3 source-only retry correction

The explicitly collected audit attempt 82422 exited 1 before admission and
before the auditor. Its old guard tried to parse the immutable missing-session
record's `2026-12-10 13:53:49 UTC` using the general ISO parser. The original
record and failure/terminal files remain unchanged. `known-counterexample.json`
binds those retained repository records; this author did not dereference the
external attempt receipt or proof artifacts.

This is a new generation, not a repair to the failed evidence. The source
change is confined to a new `missing_collection_timestamp` function and the
single call from `validate_missing_collection`. It requires exactly ASCII
`YYYY-MM-DD HH:MM:SS UTC`, validates the calendar with the datetime constructor,
and compares an explicit zero-padded numeric UTC roundtrip. ISO, offsets,
fractional seconds, Unicode digits, padding changes and invalid calendar/time
values are rejected in this one field. All other timestamp parsing remains
unchanged. The inherited function ASTs match after only the listed schema
version changes and this single call are normalized.

The first draft used `strftime` for the roundtrip. Its new pure harness blocked
an import request in Python's formatting path. The exact draft source, first
test results and tool failure are retained separately. The final numeric
roundtrip needs no import callback. Final checks pass: 158 semantic cases,
36 fake buffer cases, 36 recipe/loader cases and 50 timestamp/delta cases.
The fake buffer and semantic fixtures are not real artifact/hash observations.
The timestamp regression uses the entire exact retained missing-session record.
No actual guard, runner, auditor, archive, lock or process operation ran here.

The unchanged completed auditor remains SHA256
`20689f1ac7506fbc8303c5910b103dd73315da8946b51ef9cfd882e8378d5c69`.
It still verifies the complete 106-command chain, 9733 installation frame,
prior242 lineage/raw audit lines, exact516 exports, definitions/state/registry,
and its final shared snapshot. No proof requirement or resource limit changes.

## Fresh source and evidence generations

| Item | New path or schema |
| --- | --- |
| Guard | `verification/cloud/evidence/guard-hol-remaining100-completed-audit-v3.py` |
| Recipe | `verification/cloud/hol-remaining100-completed-audit-launch-recipe-v3.json` |
| Guard source review | `verification/cloud/hol-remaining100-completed-audit-root-source-review-v3.json` |
| Guard source-review schema | `hol_remaining100_completed_audit_root_source_review_v3` |
| Activation schema | `hol_remaining100_completed_audit_root_activation_v3` |
| Fresh absence schema | `hol_remaining100_completed_audit_root_absence_v3` |
| Admission schema | `hol_remaining100_completed_audit_admission_v3` |
| Job evidence | `/workspace/.proof-native/hol-remaining100-completed-audit-jobs-v3` |
| Child audit directory | `verification/cloud/evidence/hol-remaining100-completed-audit-actual-v3` |
| Outer directory | `verification/cloud/evidence/hol-remaining100-completed-audit-outer-v3` |
| Root preparation directory | `verification/cloud/evidence/hol-remaining100-completed-audit-activation-v3` |
| New recovery certificate | `verification/cloud/evidence/hol-remaining100-reconnect-v2/root-recovered-session.json` |

Recovery keeps the same exact 26-field
`hol_remaining100_root_recovered_session_v1` semantic contract. Root must issue
and independently review its actual successor after preserving the entire
failed V2 generation and recording fresh absence. It must include the old106
producer receipts, actual failed audit 82422, and every actual intervening
preservation job with real tool collection, outcome, start and receipt refs.
Root reports the failed guard leader as PID/PGID12585, start_ticks391800, and
outer/runner PIDs12574/12577. These must join the complete authenticated
absence coverage; the failed audit is not a zero-command run. No new actual
certificate, absence, preservation receipt, activation or resource observation
is manufactured in this source packet.

The original42729 transport gap remains explicit: original tool terminal and
parent exit were not reobserved. Successful recovery metadata grants only
read-only completed-auditor admission. A compiler launch requires a separately
reviewed later boundary. All proof/full flags and every actual candidate
anchor remain false or null.

## Outer successor and root activation

The separate `hol-remaining100-completed-audit-outer-source-v2` packet targets
the V3 recipe and fresh outer directory. It keeps the existing combined-stream
base64 envelope, PID/start records, exclusive files and failure preservation.
Its runtime outcome schema remains
`hol_remaining100_completed_audit_outer_outcome_v1`; the field contract is
unchanged. Both runner/guard `-I -B -c` exact-buffer loaders are regenerated
from their new source pins. The outer exact-buffer loader targets only its
new wrapper source and checked hash.

The guard source-review hash cannot exist before source review. The new outer
therefore takes that closed descriptor from the exact concrete binder result,
requires the fixed V3 review path, authenticates its bytes, requires that exact
descriptor in the separately pinned outer root review's checked_files, and
checks its V3 schema, false acceptance/authorization, empty findings and exact
recipe/guard/helper pins. This is the explicit replacement for the old outer's
literal V2 source-review hash. No bare unbound review path is accepted.

Root outer source review uses the same ten fields as before, now schema
`hol_remaining100_completed_audit_outer_root_source_review_v2`. Its SHA is
passed in the concrete outer tool arguments after root issues that review.
Source clearance still does not activate execution. The binder retains its
exact eight late-binding fields and returns inert concrete V3 source bindings.

Root must complete expensive source/metadata checks before issuing fresh
absence/resources and the 17-field V3 activation. Required measured headroom
is 9GiB and disk4GiB; policy remains 3600 seconds, 2GiB cap, 7GiB reserve,
0.1-second samples. The 120-second activation bound is checked again directly
before outer Popen and at guard entry after linux_job hashes its declared
inputs. Do not precreate any child/job/outer output directory. Old failed
output directories cannot be reused. Every later failure must be collected
and preserved before any further successor is considered.
