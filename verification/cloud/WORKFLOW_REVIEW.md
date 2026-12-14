# Workflow review — 2026-12-14

The V13/V14 historical-object recovery route is paused. The next Rocq action
is an independent fresh build of the pinned 694-module closure, using
`rocq_fresh_v2.py` and the existing bounded serial `linux_job.py` runner.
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

## Remaining work

The previous promotion attempt has 692/694 compiler markers: 577 certificate
reuses and 115 fresh compilations. Module 693 failed; its syntax repair is still
uncompiled. Module 694 and the full recursive audit remain pending. The fresh
route intentionally recompiles all 694 rather than inheriting those objects.

Beyond that batch, substantial proof work remains in both systems: general
inductive/recursor interpretation and installation; complete frontend and
checker semantics; actual worker, waiting, installation, identity and result
behavior; allocating ConAgua guards, installation, folds and fuel; the full
compiler/ABI/ISA/encoded-artifact execution chain; definition-level capstones
and final integrated audits. See [remaining obligations](../STATUS.md#remaining-obligations).

Prepared HOL stage 2 and stage 3 work expects 146 and 129 exports respectively;
those are pending replay scopes, not the entire remaining HOL development.
The actual x64 unified run covers eight kernels and 22 bounded properties, not
the complete checker machine theorem. There is no defensible overall completion
percentage or finish date from these component counts.
