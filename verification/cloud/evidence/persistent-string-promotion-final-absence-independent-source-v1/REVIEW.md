# Blocked final-absence collector V1 source review

The frozen V1 collector is blocked before execution. Its validate_prepared
requires the complete leader vector to be globally sorted. The unchanged V8
later_history preserves its context leaders and appends later receipt leaders;
it does not globally sort the result. Its exact absence validator compares full
leader maps and separately checks sorted groups, allowing that authentic append
order. Root must not rewrite a pure preparation result merely to satisfy the
collector's extra ordering predicate.

An independent source-only witness uses 234 invented higher-PID leaders followed
by two invented lower-PID later leaders, all 236 unique valid records, plus 20
valid control PIDs. The unchanged V8 full absence validator accepts the complete
13-field absence with that leader vector. Collector V1 rejects the same prepared
vector with `canonical unique prepared groups`. Sorting only the fictional vector
makes V1 accept, isolating the mismatched predicate. The witness does not read any
actual preparation, history, process, resource or payload record and calls no scan.

The entire collector, source contract, source-loading closure and relevant V6/V8
predicates were read. Its protected raw-scan recording, control PID rejection and
exact projection are retained observations, not a source clearance. The author
declares 44 checks; these were inspected but not rerun after the concrete blocker
was confirmed. The needed successor removes only the ordering requirement while
retaining complete supplied vectors, full typed leader validation, unique groups,
exact counts and all raw/failure checks. Its new source and path generation require
separate review. Frozen V1 source and all its author failures remain untouched.

`source_review_passed=false`, `execution_authorization=false`,
`actual_scan_called=false`, `proof_acceptance=false`, `full_port_complete=false`.
