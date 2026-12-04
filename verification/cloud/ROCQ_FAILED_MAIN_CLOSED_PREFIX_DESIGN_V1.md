# Separate certification of the failed Main run's closed prefix

This is a design only. No extractor, certificate, auditor, consumer, test,
preparation or proof job is supplied or executed. Only frozen source helpers
and archived metadata were inspected; the live failed build and current
toolchain were not read. Exact inputs and inspection limits are recorded in
`rocq-failed-main-closed-prefix-design-v1.json`.

## Concrete boundary

The preserved 1b44 Main generation ended with collected outer exit **1** and
`status=not_passed`; it has no final kernel receipt. Its full archive is
`b8d4cc78325b2f375dfc9fd94f491fdf2559fcae33c61cffc76046e690968e1c`.
Archived actual coqdep order and 1,713 completion markers establish a candidate
closed prefix: 269 `reused_partial_certificate` objects and 1,444 actual Main
compiler results. Every local import of those modules is inside that prefix.
The unique maximal frontier is `SourceParallelWorkerStopAvailability`; its
source dependency closure covers all 1,713 modules. It is the only completed
member of the original seven-target list.

The failed module is position 1,714,
`SourceParallelWorkerQueueMutexAvailability`. It and the eight remaining
modules have no successful completion marker in this boundary. Its recorded
compiler exit is 1, with a tactic error at line 302. Its failed attempt has
four raw evidence files; no `final-memory.json` or successful object is
invented. The entire failed suffix and original 1,722-source plan remain
preserved as failure provenance, outside the new checked subset.

These archive facts are structural evidence for designing a verifier. This
inspection did not perform full receipt validation, recursive verification of
the 269-object origin, current toolchain verification or a new kernel audit.

## Recommended route and noninterchangeable records

Use separately named files, provisionally `rocq_failed_main_prefix.py` and
`review_rocq_failed_main_prefix.py`. The first has distinct prepare and execute
phases; the second is a read-only completed-certificate verifier. A later
consumer is a separate source task. None imports a failed result into the
success-only Main auditor, issuer or certified-Main consumer.

| Record | Meaning and mandatory external anchors |
| --- | --- |
| `rocq_failed_main_prefix_request_v1` | Reviewed extraction request: exact failed result, identity, request, literal launch/review, outer-exit collection, last failed receipt, archive/manifest/inventory and prior269 certificate; selected unchanged prefix, fresh destination and reviewed exact subset boundary. All hashes are explicit caller inputs. |
| `rocq_failed_main_prefix_preflight_v1` | Preparation only: frozen helper hashes; complete full-plan/suffix verification report; exact subset order, frontier and plan hash; original-to-new copy manifest; complete metadata snapshots; current toolchain/source/evidence identities; request hash. `status=prepared_no_kernel_execution`. |
| `rocq_failed_main_prefix_kernel_result_v1` | A **new** kernel result for the copied subset, with its own commands/receipts, preflight/request/copy-index anchors, exact 1,713 closure/frontier, resource contract and four empty assumption categories. Never an amended historical Main result. |
| `rocq_failed_main_prefix_completed_review_v1` | Independent reconstruction from explicit result/preflight/request/failure anchors, complete two-pass lineage, combined final evidence observer and separate actual outer collection/group observations. |

All records use strict JSON, exact key sets, primitive types, explicit lowercase
SHA256 anchors and `proof_acceptance=false`, `full_port_complete=false`.
Producer results and completed reports also keep `usable_as_origin=false`:
recognition by a future separately reviewed consumer requires explicit bounded
reuse authorization and its own whole-new-closure kernel check. A preparation
record is never a kernel certificate. Failure or interruption preserves a
not-passed record; there is no overwrite or resume.

The initial implementation should support only the exact reviewed 1b44
producer shape and a first failed compiler attempt after a contiguous closed
completion prefix. Generalized failures, resumed/chained producers, archive
relocation and alternate origin kinds should be refused.

## Verification before preparation

1. Require the externally reviewed failed result/identity/request anchors
   `5074f78f…`, `2df612e2…`, `d3765bfe…`, launch `b7cf2fc2…`, outer collection
   `fbc591cc…`, failed receipt `1e14d885…`, archive `b8d4cc78…` and preserved
   inventory `a97c8efe…`. Validate the complete failed result schema, primitive
   false flags, nonempty exception and absence of success/kernel fields. Match
   the actual literal launch and fixed 1b44 request; never infer reviewed
   limits from a mutable request alone. Root's preserved exit-1 collection
   remains exit 1. Any quiescence observation uses the **last failed compiler's**
   actual receipt leader identity, not a nonexistent Main kernel or invented
   producer PID; preserve a fresh post-collection observation if required by
   the preparation contract.
2. Recursively verify the original partial269 certificate `6f76e7cf…`, its
   preflight `7ccfeb7b…`, and ultimate fresh-build identity `a5e66dff…` through
   the unchanged strict partial-origin validator. Reconstruct the full Main
   origin-index/snapshot map from that result and compare the anchored Main
   identity, runtime, complete library/tool inventory and helper pins. Preserve
   the original b640 resource-authorization limitation rather than fabricating
   independent historical approval.
3. Verify the full **1,722-module** source plan, complete pins, all historical
   staged sources and authoritative original coqdep sort/adjacency receipts,
   including exact commands, inputs, outputs, raw evidence and policies. The
   original command inputs include full-plan sources and exact Main controls;
   do not substitute a truncated plan into their historical receipts. Validate
   original external source controls against their preserved anchors. The
   simplest first route requires canonical original generations and controls
   to remain available and unchanged. Any source repair belongs in a separate
   reviewed path/root; archive-relative reconstruction of missing originals is
   a separate design, not an implicit path rewrite.
4. Derive the completed set from verified markers and objects, then prove it
   equals the actual sort prefix before the failed module and is recursively
   dependency-closed. Recompute the unique maximal frontier and its exact
   reachable closure. Compare all names and hashes with the independently
   reviewed boundary; counts alone are insufficient. Require exactly 1,713
   `.vo` files/markers, exactly 269 copy records and no failed/suffix object or
   marker. Other archived auxiliary files remain in the preserved generation
   and are not copied as proof objects.
5. For each of the 1,444 newly compiled modules, reconstruct its actual Main
   `coqc` receipt, exact source/prerequisite/control input set, output hash,
   resource policy and marker. For each reused module, reconstruct its Main
   copy record and retain the full original-compiler → partial269 copy/kernel
   → Main copy history. Verify every prerequisite source, object and marker
   hash; a Main copy is never renamed a compile.
6. Reconstruct exactly 1,447 historical command references: two passing full
   coqdep commands, 1,444 passing compiles in actual sort order, then one failed
   compile. Passing commands use the existing success-receipt checker.
   **The last failure needs a separate narrow checker**: bind nonzero exit 1,
   exact runner/executable/cwd/argv/policy, the 49 input hashes, expected output
   path, absent successful output/marker and all four retained raw files.
   Do not route it through a passing-receipt API, require a nonexistent
   final-memory record, or let it supply a reusable object.

Keep both a combined byte/alias/inventory observer and supported-prefix scans.
Reject unsupported nested directory aliases, dangling or special nodes before
inventory byte reads. Final metadata scans must compare exact permitted bin/lib
file membership to the anchored library map, retaining supported root/ancestor/
scan-root and inventoried regular-file aliases. Recheck complete source,
artifact, receipt, raw-evidence and file-set inventories after verification.

## Fresh copy generation and new kernel

Only after all preceding checks pass, create a fresh canonical nonoverlapping
directory. Copy the 1,713 source/object pairs with exclusive durable writes,
readback hashes and regular single-link identities. Each new copy record binds
the historical failed-Main marker, complete appropriate lineage, original and
destination hashes/paths, destination prerequisite hashes and the failed-run
anchors. It says byte copy, never compilation. Preserve complete original
metadata/raw-evidence snapshots plus an exact snapshot tree/index; retain all
original generations. The full failure archive is provenance, not a new source
of unchecked or relabeled proof objects.

The reviewed preflight hash is the execute phase's explicit input. Execute is
one shot and compiles **nothing**. Two inexpensive fresh coqdep commands on the
copied subset are recommended, at 1 GiB/120 seconds with 7 GiB reserve; their
complete actual sort/adjacency must equal the independently derived subset.
This checks the new namespace/copy closure without altering historical receipts.

Then run a new guarded `coqchk -silent -o -R . ConLeche` for the derived frontier
`ConLeche.SourceParallelWorkerStopAvailability`. Recursive closure verification
must prove that this covers all 1,713 copied modules; listing all 1,713 explicitly
is a safe alternative if preferred. The fixed kernel policy is **16 GiB,
3,600 seconds, 7 GiB reserve**: measured admission needs 23 GiB headroom. Refusal
is preserved; no speculative cache credit or reduced reserve. Time and memory
sufficiency are not promised.

Every new receipt binds all corresponding source/object inputs plus the request,
preflight, subset/full-plan controls, copy/index/snapshot manifests, selected
archive or ordered archive-part anchors, frozen producer/helper sources and
tool identities. The whole recursive kernel input map includes every copied
source and object. It must exit zero with exactly one valid context summary
and all four unsafe categories empty.

Before and after execution, redo recursive269 and complete failed-prefix
verification, compare exact preflight/copy identity, and verify current toolchain
bytes/membership. Use **one retained final observer** for new dependency,
compiler-history, copy and kernel receipts, all raw files and exact inventories.
The final kernel receipt must enter that same observer, not a discarded local
audit. After remaining provenance work, recheck the retained union and finish
with supported-type/exact-prefix-membership guards. Return only previously
verified anchors. Finite checks are not atomic snapshots.

## Independent audit and future reuse

The new read-only completed verifier must pin the frozen extractor after source
review and independently reconstruct both original histories, all copied files,
all controls, exact command order, the new whole-subset kernel and resources.
It requires explicit result/preflight/request and failed-generation anchors and
repeats the full reconstruction with final byte/alias/inventory guards. Preserve
its raw output without inserting outer status. Root's actual execute-session
exit and post-terminal **new kernel** group observation are separate anchored
facts; neither a result file nor historical outer exit 1 becomes outer exit 0.

A later concrete consumer must be separately designed, source-reviewed and
authorized for this exact new certificate format. It must verify the new
completed certificate itself, preserve all generations and both lineages,
invalidate changed sources/imports and transitive dependents, compile every
unverified/failed/repaired/new module and run a whole-new-target recursive
kernel even when most objects are reused. It must reject its own results as
further origins. No success-only issuer or consumer is extended by an adapter.

Mathematical scope is separate: this prefix contains only
`SourceParallelWorkerStopAvailability` among the seven new Main targets.
No acceptance of the failed QueueMutex theorem, count/wait suffix, whole
overlay-to-old-caller composition, old-worker recurrence, fairness or native
identity follows. The b817/f187 scope limitation remains. Neither 1,713 checked
modules nor copied-object counts become an accepted-correspondence count.

## Existing pure helpers and alternatives

| Reuse without changing semantics | Boundary |
| --- | --- |
| 35c `Audit`, strict JSON/anchor/false-flag checks, `check_receipt` | Retain combined observers through return; passing checker handles passing receipts only. |
| d68 plan validation, actual coqdep parsers/receipt validation, dependency hashes, exclusive copy/snapshot helpers | Wrap with the new exact schemas and lexical/ownership guards; no new origin accepted by d68. |
| 5172 `subset_plan` algorithm | Reuse closure/frontier computation only, emitting a new schema; its fresh-b640 origin verifier cannot accept failed1b44. |
| 1b44 fixed resource selector and copy-record constructor; 0e strict partial-origin verification | Validates the existing269 origin and two-kind historical data; do not call the all-module success path on an incomplete plan. |
| f8ec supported topology/file-membership helper; frozen kernel-summary parser and guarded Linux runner | Reuse pure guards by exact hash; call the runner only in a later separately authorized execute phase. |

The 573 completed-Main auditor, V5 successful-Main issuer and d739 certified
consumer remain success-only and unchanged. Their expected successful result
or origin objects must never be fabricated to invoke them.

The recommended route avoids repeating 1,444 provenanced compiler commands
while adding a real kernel certification and a small, explicitly separate
trust boundary. A fresh 1,722-source replay is simpler operationally but repeats
that compilation work and may stop at another repair. Reusing only partial269
through existing1b44 needs less new infrastructure but repeats 1,444 compiles.
Direct coqchk in the failed directory is smaller but mixes outputs/new evidence
into the preserved failure and lacks clean copy provenance; it is not recommended.
An archive-only virtual filesystem/relocation adapter or generic resumed-run
verifier is a larger separate task and should be deferred.

Implementation would need source review and fake-only regressions for both
lineages, nonclosed/misordered boundaries, failed objects/markers, forged
success/failure receipts, missing raw failure files, prerequisite mutations,
source/alias/toolchain changes, special nodes, late new/raw kernel evidence,
ordinary-file additions, exact failure suffix and missing/nonempty kernel
summary. This document does not run those tests or authorize implementation.
