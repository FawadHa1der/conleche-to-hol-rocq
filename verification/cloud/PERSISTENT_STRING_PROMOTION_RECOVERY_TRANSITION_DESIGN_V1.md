# Proposed V7 scheduling transition after recovered HOL session 42729

This is a source-only design freeze, not a launchable adapter or an actual
scheduling gate. V6 and the 694-module V4 recipe are unchanged. All actual
successor audit, terminal, root-disposition, serial-boundary, resource and gate
anchors in the candidate remain null. Design consistency grants neither
compilation authorization nor proof acceptance; `full_port_complete=false`.

## Why a new source contract is necessary

V6's closed ordinary-job lane requires a verbatim successful `write_stdin`
collection for session 42729. That transport session is unavailable. The root
recovery certificate `d35e0aa7f00d6bd836e198d690e8d5e52d6a7ae5a7e1ff8493473bcac0576dea`
records 106 successful receipts and a persisted zero outer outcome, but explicitly
records `direct_tool_terminal_collected=false` and `parent_exit_reobserved=false`.
Its scope is only `independent_read_only_completed_auditor_only`. It cannot
satisfy V6's ordinary terminal contract and cannot authorize a compiler. Neither
a synthetic ordinary collection, a fabricated zero-command exit, a changed old
outcome, nor an in-place V6 patch is acceptable.

The minimal honest successor is an additive V7 guard/outer source pair, with a
new closed scheduling predicate. Freeze and independently review that pair before
any activation. Retain the V6 historical validation functions, recipe verifier,
resource and provenance checks by exact AST comparison for untouched functions;
separately review the final dispatch structure with an explicit source-delta
whitelist. Only the new scheduling lane, its pinned inputs, versioned schemas
and required source identities should differ. This packet does not implement or
approve those future differences.

## Required order and independent evidence

1. Keep the exact recovery certificate, root metadata and independent recovery
   review immutable. Retain the full ordered 106 command rows, receipt hashes,
   labels, commands, status, exits, times and leader identities; the known eight
   receipts remain an exact subset. Retain the lost-session observation and
   persisted outcome as distinct facts. Bind the recovered result and ledger
   hashes. Original paths in those records were not dereferenced for this design.
2. Execute only the separately source-reviewed, root-activated read-only completed
   auditor under its own serial lock and bounded resource policy. The frozen
   source recipe is `44cbe0a3ea1437532fb717b9ca4009dedb4fd7060fd21fefbf5e805d149cbd72`;
   its guard is `d7bbef9e4bb2f28865fe20d1081187117dbe7e9d94c8620050d759af1115a3b1`.
   Source pins are not actual audit results. A session that has not run, is still
   running, failed, or has no explicitly collected terminal cannot advance this
   transition.
3. Collect that new tool session using ordinary `write_stdin`. Retain its real
   session ID, exact tool arguments, chunk identifier, exit code, duration and
   complete output; strictly parse and bind the expected outer outcome. Bind its
   one actual `linux_job` receipt, request, resource samples, log and fresh full
   auditor report under the separate auditor contract. Rehash all bytes and
   validate canonical paths, exact field sets/types and chronology. A printed
   summary is insufficient to authenticate the whole report.
4. Independently verify the report and issue a root-owned disposition after the
   new audit was explicitly collected. The disposition schema must be specified
   and independently reviewed by root before operational V7 implementation; no
   provisional record here is a root acceptance. Expected report status is
   `actual_remaining100_exact516_exports_and_strict_chain_verified`, with 106 new
   commands, 516 exact closed exports and prefix 342, exactly the recovered
   producer result/ledger and ordered receipt hash vector. Verify the complete
   auditor's source-plan, prior-chain, source snapshots, terminal observations,
   strict receipts and Snapshot.finish evidence, not just those counts. Preserve
   the lost old transport fact. Historical registry 446/stage2 acceptance, port
   proof acceptance and full-port completion remain false.
5. Account for every actual job since the recovery boundary, including the audit,
   any later proof/audit job and every preservation/archive job. New ordinary jobs
   require actual explicitly collected terminals, complete command receipts and
   all known control PIDs. Failed proof outputs remain ineligible as any origin;
   require independently verified whole-generation preservation and the separately
   collected preservation jobs. Root must assert the history and receipt listing
   complete. There is no generic lost-session bypass: a further lost session needs
   a separately frozen and reviewed recovery contract.
6. Independently verify a new root serial boundary after all those collections,
   independent/root report dispositions and required preservation are complete.
   Revalidate the complete historical 124-group baseline through V6's existing
   historical and preservation predicates, then form the exact union of those
   124 leaders, all 106 recovered leaders, the new auditor and every later actual
   leader. Include every known launcher/control PID, including all eight in the
   recovery certificate and the old HOL producer identity. Do not treat a previous
   fresh absence as current. Require a new raw process scan, nonempty observation
   set, reparsed stat identities, and empty errors, members and disappeared lists.
   Exact PID/start-time identities and chronology retain V6's strict semantics.
7. The transition only establishes consistent serial eligibility. A distinct,
   independently reviewed V7 source clearance and root one-shot scheduling gate
   must authorize the exact preserved 694 recipe. That gate binds all new source,
   audit/disposition/history/boundary hashes, finite same-byte input snapshots and
   fresh resource observations. Retain V6's final Snapshot.finish-before-final-
   absence ordering and no provenance/resource callbacks after that last scan.
   Retain its checked-buffer preimport guard, strict isolated unoptimized Python,
   environment override rejection, exact interpreter identity, normal module-cache
   handoff, canonical file/symlink checks, exclusive destinations, inner proof
   lock, and fail-closed dispatch. A supplied boolean is no substitute for these
   operational checks.

## Unchanged proof recipe and limits

The recipe remains exactly V4 hash
`cf5d7d517447a7f2e63e0b3446723532b7d2fd57fff28f2ffdf34f1801f240e1`:
694 modules, 6,675 import edges, eight targets, 577 reuses from the original
583-module certified origin and 117 fresh compiles. The original certificate,
source pins, topology, driver, request serialization, argv, fresh-module ordering
and origin derivation remain byte-bound. Keep current PersistentOps source 7c;
the transition does not substitute another source or rebuild the recipe around
later 879-module work. Failed 628/694 outputs or archived objects are never reuse
origins. The original origin artifacts must still pass V6's actual preflight;
this design did not inspect them.

Retain the 11 GiB admission headroom floor and 4 GiB free-disk floor. The baseline
fresh compile policy is 4 GiB / 300 seconds, dependency policy 1 GiB / 120 seconds,
recursive kernel policy 4 GiB / 3,600 seconds, with 7 GiB reserve and 0.1-second
sampling. Preserve the complete historical resource contract byte-for-byte: it
contains one historical 512 MiB exact-source exception and six pending 1 GiB
exceptions, but only the original three selected 1 GiB / 45-second exceptions
apply to the 117 fresh compiles. Do not add exceptions or confuse the whole
historical exception pool with the selected three. No cap is an allocation
reservation.

Preserve the exact recipe build, log and outer destinations if actual preflight
still finds them fresh. Occupied destinations require refusal; they do not grant
resume, overwrite or retry authority. This design made no destination, runtime,
binary, generated-source, artifact, receipt, resource, process, lock or archive
inspection.

## Pure model and tests: precise limits

`transition_model.py` is a pure supplied-metadata consistency model. It assumes
that its authority, report, collection, identity and scan inputs were already
authenticated by the future operational validators. It performs no byte-source,
raw-process, canonical-path, alias, receipt-content, resource, lock or kernel
verification. Its synthetic fixtures use `/synthetic-only/` descriptors and dates
in 2040; they are not actual gate candidates. The model's `raw_stat_reparsed`,
`output_matches_outcome` and report-verification booleans are abstract assumptions,
not acceptable operational evidence. No operational code should import this model
as its gate or manufacture those booleans from mere record presence.

The model explicitly represents a special immutable recovered-42729 lane and a
separate newly collected ordinary-job lane. It intentionally refuses zero-command
new jobs and all other recovered sessions. Supporting a later pre-command refusal
would require an explicitly reviewed extension preserving V6's exact root
diagnosis semantics; no exception is inferred here. The model orders the audit
disposition before later jobs, a conservative design restriction. Failed later
jobs link to separately collected preservation sessions and require verification
before the final absence.

Three synthetic positive cases and 76 negative cases passed. The negatives cover
receipt substitution/omission/order, insufficient recovered scope, invented old
collection, unbound future audit, incorrect audit counts/report/chain anchors,
missing independent/root disposition, ordinary terminal mismatch, PID/group
omission, stale/live/error/disappeared scans, failed-generation reuse and missing
preservation, bad chronology, type coercion, extra fields and acceptance widening.
Passing positives return only `transition_consistent_not_authorized` with every
authorization/acceptance flag false.

The first isolated harness attempt refused an unprepared `copy` standard-library
import before tests ran. Its failed terminal is retained separately. The corrected
runner imports its standard library before installing its audit hook, reads only
the two model/test sources, and exclusively creates its two results. Its hook
rejects other file paths and subprocess, socket and shell execution. The model source was unchanged
across the test. The successful terminal and complete test outcomes are retained.
The source metadata packet's first check also refused an incorrect assumed status
label `ok`; the actual retained rows all say `command_passed_not_proof_accepted`
with exit zero. The draft and failed terminal are preserved, and the corrected
finite check passed without changing any retained metadata.

Before V7 can be operational, root must close and freeze the actual auditor
terminal/disposition schemas and explicit source-delta contract, obtain independent
V7 source review, run the authorized auditor and collect it, independently verify
its full report, finish every queued actual/preservation job, and independently
verify the fresh root boundary. All of those future anchors remain null here.
