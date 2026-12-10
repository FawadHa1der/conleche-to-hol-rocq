# Independent G04 artifact observer V2 source review

Disposition: **clear for root source review; no execution authorization**.

Reviewed source: `bd9240c00b72f7be9227f7be047847bf71b51f2042fc26f436d2f07dbe6501b6`.
The author source, source packet, prior rejected source, negative review, and
frozen 73/152/265 inputs were not modified. This independent packet only adds
review fixtures, observed test returns, and source-control checks.

## Prior blockers

All three reproduced V1 blocker families are corrected in this source:

1. Non-root metadata calls take exactly one component and an anchored `dir_fd`.
   Every ancestor is opened with no-follow and directory-only flags and checked
   against captured inode identity before the next component. Lexical parents
   are explicitly resolved before leaf metadata is read. No absolute lstat or
   readlink can follow an unchecked lexical ancestor alias. Independent owned
   fixtures replace an ancestor with a symlink both before its open and after
   the original directory FD has been acquired; the first refuses the open,
   while the latter stays anchored to the original inode and then refuses the
   changed path. Neither reaches byte access through the replacement alias.
2. Exactly one leading slash is required before any I/O. Double-leading-slash
   catalog roots and direct/normalized forbidden-root paths are rejected.
   Symlink target resolution refuses forbidden canonical components before
   requesting their metadata, including indirect and relative alias chains.
   Forbidden-target cases are entirely in-memory; no real forbidden tree was
   accessed or linked into a fixture.
3. Both directory walks assign cleanup ownership to the verified child before
   closing its previous parent. Independent guarded real fixtures inject an
   exception after a successful parent close, separately for a newly opened
   directory and a newly opened regular file. Both child descriptors close and
   no bytes are read after the failed handoff. This is fault injection, not an
   observation of a spontaneous kernel EINTR. The documented Linux no-retry
   behavior avoids accidentally closing a reused FD number.

## Conservation and checks

Independent AST comparison confirms all constants and imports are unchanged;
`_OS` differs only in its docstring. The only modified existing `_Capture`
methods are `bind`, `raw_identity`, `resolve`, and `open_canonical`, with the
two explicit helpers `record_identity` and `entry_identity` added. Hashing,
inventory, final identity/membership closure, complete before/after passes,
closed catalog/output shapes, bounded counters, and the unconditional closed
activation function remain unchanged.

All 41 author cases were reproduced. This includes the author's nine adapted
prior-review cases; those remain author regressions. Fourteen additional
independent cases passed. The independent tests use the author's syscall-only
in-memory model for model cases, with new adversarial sequences and assertions;
their guarded real OS adapter and fixture cases are independently implemented.
All real files were exclusively owned disposable `/tmp` fixtures. Outside them,
only `/` and `/tmp` ancestor identity/descriptor traversal was permitted. Byte
reads and enumeration remained inside the owned roots, and all tracked FDs were
closed. The frozen binder's pure `validate_observations` accepted a supported
fixture with an empty file, regular file, alias, and complete inventory.

The actual test tool returned exit 0 (`567e7e`). Full per-case logs and the exact
tool arguments/result are retained. All named author case statuses match the
author's retained combined result; elapsed test durations are not claimed to be
byte-identical. No test or source-review run failed in this independent packet.

## Scope

There was no actual catalog construction, proof/toolchain artifact observation,
process/resource/native-map/lock access, production entry, compiler, proof child,
gate, root execution activation, or ordinary-job terminal acceptance. The CLI
remains closed. Source review is not production observation or root clearance.

Finite checks do not provide an atomic snapshot or prove absence of every
write-and-restore interleaving. Repeated anchored walks have not been benchmarked
on the installation. The frozen265 directory-alias inventory limitation remains
unchanged; this review does not broaden inventory roots or relax interface or
mapped-file requirements. Native origin, catalog ingress, metadata/clock
producers, runtime capture/outer collection, actual receipts, correspondences,
and final recursive kernel audits remain separate obligations.

All execution, activation, readiness, proof-acceptance and full-port flags remain
false. Actual observer and terminal anchors remain null.
