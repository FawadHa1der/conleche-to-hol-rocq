This separate auditor is prepared for the planned con-agua native phase. It has
not inspected a completed con-agua receipt, mutable build outputs, or the bulk
Lean distribution, and does not claim that the phase has completed.

It pins and imports the reviewed con-leche v2 auditor only for phase-independent
pure gates: final runner completion, canonical receipt paths, strict primitive
checks, warning classification, visible cgroup accounting, OOM history, and
read-only helper loading. The con-leche auditor and frozen worker remain unchanged.
Con-agua-specific gates enforce 16 GiB RSS, 43,200 seconds, 7 GiB reserve, and
23 GiB admission headroom; valid durations beyond the con-leche limit are tested.

An actual invocation requires the coordinator's final canonical receipt.json
and explicit SHA256 anchor, followed by a new exclusive report path. The first
receipt gate precedes any worker, phase, artifact, source, or tool-distribution
read. The whole raw request/receipt/evidence chain is rebound again at the end.
Only the worker's hardened read-only Git probes may launch during the audit;
Lean, Lake, compilers, scripts/lake, and lock-taking runners are never invoked.
The coordinator schedules the eventual distribution and artifact reads only
after the native phase has completed and this auditor has independent clearance.

The audit reconstructs the pinned plan's exact command/input/output contract,
main and Kraken source bytes/revisions/metadata, both exact package manifests,
selected nightly toolchain and installation inventory, compiler wrapper and
cold environment. The actual build and freshness commands must use the pinned
Python with -I -B and the project scripts/lake wrapper. Five default targets
expand to 1,721 explicit modules and 6,884 baseline artifact paths; the frozen
worker also verifies all produced artifacts and fresh module-system trace facets.

The only artifact owners are project, Kraken, and warning_log_store. Cold-cache
mappings, artifact caches, staging directories and symlinked staging paths are
refused. Any retained diagnostic warning-store record must correspond to its
non-synthetic project trace, input hash, module path and retained log entries.
The store is optional diagnostic output; complete trace and raw-log inspection
remains required. Errors and admitted-declaration trace/store warnings fail;
other warnings and raw warning/error lines remain pending independent scope review.

Successful audit status certifies only recorded build integrity. It does not
establish native semantic correspondence, generator/fixture coverage, or full
port acceptance. proof_acceptance and full_port_complete remain false.
