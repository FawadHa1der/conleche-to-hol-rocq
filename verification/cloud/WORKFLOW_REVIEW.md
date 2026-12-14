# Workflow review — 2026-12-14

The V13/V14 historical-object recovery route is paused. The independent
fresh build of the pinned 694-module closure passed using `rocq_fresh_v2.py`
and the bounded serial `linux_job.py` runner.
The full project goal is unchanged and `full_port_complete=false`.

## Process changes

The recovery route accumulated review of generated wrappers, review issuance,
and review of issuance, while treating the entire historical evidence closure
as mandatory live input. This added substantial work without advancing a proof
endpoint. One recent selection branch produced 63 source/control evidence files
(445,354 bytes) to derive three operational source files (33,494 bytes).
Those checks are preserved, but they are not proof-completion credit.

For new work:

- Review substantive proof and runner changes once, independently. Routine path
  selection, metadata updates and Git operations do not need a new hierarchy of
  generators, held reviews, canonical issuers and post-issuance reviewers.
- Preserve old evidence in Git and its existing archives. It need not all be
  live input to an independent fresh proof build.
- Use direct, readable scripts and existing runners. Introduce a new abstraction
  only when it solves a concrete recurring problem.
- Allocate agents to actual proof gaps and focused independent review, rather
  than expanding the wrapper chain. Root coordinates Git and serial proof jobs.
- Report compiler execution, recursive kernel acceptance, correspondence, and
  whole-project completion separately. File and assertion counts are not progress
  percentages.

The old route's 15,721-input monotonic capture, historical archive provider,
H/K/R accounting and capture-specific caps remain requirements **if that route
is resumed**. They are not prerequisites for an independent source-only build.
No failed capture is reclassified as successful, and no consumed gate is reused.
All sealed historical source and failure packets remain unchanged.

## Requirements retained

Keep exact upstream definitions and theorem statements, explicit premises,
pinned sources and toolchain, authoritative dependency analysis, bounded serial
execution, actual logs and command receipts, failed-output preservation, and
complete recursive kernel/assumption audits. Never substitute a modeled or
conditional endpoint for the requested actual execution correspondence.

The fresh build must start in a new directory and compile every project module.
It imports no historical project `.vo` files. Its compile limits retain the
already-reviewed exact-source policy from `rocq_extend_partial_v3.py`: the
512 MiB CoreGrowth exception, six 1 GiB pending-source exceptions, the existing
384 MiB/45-second push/writer bounds otherwise, and 4 GiB/300 seconds for other
modules. Recursive kernel checking uses 4 GiB/3,600 seconds and a 7 GiB reserve.
Resource admission and process monitoring remain active. A limit failure must
be inspected and preserved; this decision does not raise any bound.

Read-only feasibility checks found all 694 sources matching the V8 source pins:
3,010,307 bytes, 6,675 import edges, eight targets covering the complete closure.
The three external generated sources and installed toolchain paths are present.
These observations do not claim compilation or kernel success.

## What the new route changed

The old 692/694 promotion attempt remains a failed historical run. The
independent build compiled all 694 and passed the recursive check. Subsequent
runs verify the original compiler receipt, source, toolchain and dependency
objects before reusing any module in a fresh directory. The 242-module
x64 run compiled only three new modules and checked all 242 recursively.

The 239-module store check took 145.53 seconds in the kernel. After linking
the driver through entry, the 242-module check took another 137.26 seconds.
Both results are preserved. For connected changes that are still under
development, use short bounded compiler diagnostics or the incremental
driver's compile-only mode. Group their endpoints for one complete recursive
check before claiming any new checked result. A diagnostic timeout is a
failed experiment and gives no proof credit. Keep failed sources and logs.

The [399-module dispatch run](evidence/x64-prologue-v4/README.md) applied
this approach. The first two builds isolated failures at modules 338 and
392. Local trials exposed an opaque definition, a byte-index conversion,
scope ambiguity and an expensive CALL postcondition conversion. The final
build authenticated 391 earlier compiles, compiled eight modules and spent
157.57 seconds on a single complete recursive check. No intermediate kernel
check was needed for the entry prologue or the CALL proofs in isolation.

For the Main worker build a separate issue was measured headroom. Inactive
file cache counts toward the cgroup's memory.current. Read-only cache advice
on task-owned inactive files allowed the next live measurement to reflect
reclaimed memory. Never count estimated reclamation, exceed a resource
policy or discard compiler evidence to gain admission.

The HOL replay reproduces the mathematical baseline before the new modules.
The first two runs spent most of their time in that prefix. Review the next
dependent proof scripts together where there is a specific shared issue.
Compilation alone cannot expose failures in a dynamically loaded proof.

## Remaining work

Beyond that batch, substantial proof work remains in both systems: general
inductive/recursor interpretation and installation; complete frontend and
checker semantics; actual worker, waiting, installation, identity and result
behavior; allocating ConAgua guards, installation, folds and fuel; the full
compiler/ABI/ISA/encoded-artifact execution chain; definition-level capstones
and final integrated audits. See [remaining obligations](../STATUS.md#remaining-obligations).

HOL stage 2 passed its 146 export checks and independent registration review.
[Stage 3](evidence/hol-linux-stage3-single-v1/README.md) passed all 129 new
exports and 19 declaration checks. The [remaining inventory](evidence/hol-linux-stage3-single-v1/knot-inventory.json)
records the 1,353 pending entries in the recursive promise plan.
The actual x64 unified run covers eight
kernels and 22 bounded properties. The newer dispatcher theorem reaches
ca_f_check_a with the generated argument. The complete checker machine theorem
remains open. These partial and overlapping counts cannot establish an
overall completion percentage or a finish date.
