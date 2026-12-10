# Independent artifact-observer source review V1

Disposition: **blocked pending source corrections**.

Reviewed source SHA256:
`fec9467d620ba754e253fa1b0adfae7c496eb057c38771a8c131ba4efcd85aff`.
The author source, design and frozen 73/152/265 inputs were not modified. This
packet contains only independent source-review material and exclusively created
evidence files. The CLI and `_production_bytes` entry were not invoked.

## Reproduced blockers

1. **Unanchored metadata follows an unchecked ancestor alias.** `bind(path)`
   starts with `raw_identity(path)`, which calls absolute-path `lstat` before
   resolving or checking the ancestors. A model-only `/sample/alias -> /proc`
   and `bind('/sample/alias/fictional-entry')` consequently requests metadata for
   the fake `/proc/fictional-entry` target before canonical-scope refusal. No real
   resource path or real external symlink was used. Moving just this first call
   after resolution would not address later ancestor races: metadata operations
   need an anchored no-follow parent descriptor and no-follow `dir_fd` operations,
   or equivalent protection, throughout identity capture.
2. **The forbidden-root check accepts double-leading-slash paths.** Pure
   catalog tests accept `//proc`, `//sys` and `//dev` roots. `PurePosixPath`
   preserves exactly two leading slashes while Linux treats them as the same
   filesystem root. These paths bypass the initial configured prefix checks.
   Rejecting them or canonicalizing before every scope check is necessary.
3. **A parent-close exception leaks the newly opened child descriptor.** In
   `open_canonical`, the child is opened and checked, then the prior parent is
   closed before `parent` is updated to track the child. A guarded owned-file
   fixture performs the real parent close and then injects an `EINTR` exception.
   The child directory FD remains open and untracked by the producer cleanup.
   Test teardown closes it explicitly. The handoff must retain cleanup ownership
   of the child before any potentially failing parent close.

The initial eight-test run reproduced the alias and descriptor failures. The
expanded nine-test run has five failing subcases across the three families above
(three double-slash cases, one ancestor-alias case and one FD-handoff case), with
no harness errors. Both failure records and source/test snapshots are preserved.

## Passing bounded checks

The independent suite also confirms an unconditional closed activation function;
complete intermediate-alias capture on a supported in-memory layout; refusal
bounds for paths, entries, path text, individual file bytes and total read bytes;
and supported real owned-file output accepted by the frozen binder's pure
`validate_observations` helper. A catalog alias, regular file and nested directory
produce the expected complete files/paths/trees shape.

Guarded real `_OS` cases refuse a leaf swapped to a symlink or FIFO before byte
access, reject a replaced ancestor directory before using its wrong descriptor,
detect a late regular inventory member despite omitted directory timestamps,
and reject metadata changes during reads. Readonly, nonblocking, no-follow,
close-on-exec and directory-only ancestor flags are asserted by the guard.

## Scope and limitations

All real IO was restricted to exclusively owned disposable `/tmp` fixtures,
plus `/` and `/tmp` identity/descriptor traversal. Enumeration and byte reads
stayed inside each owned root. The close-fault case is deliberate fault injection
after a successful real close, not a claim that the kernel spontaneously returned
that error. Registered descriptors and temporary files were cleaned after every
case, including failing assertions.

Forbidden-path tests use only dictionaries and pure catalog parsing. There was
no actual proof/toolchain/artifact payload, process, resource, native-map,
metadata-tool, lock, gate or production entry access. This review does not cover
future CLI/catalog ingress, actual catalog construction, complete installation
performance, observer native origin, actual ordinary-job receipts, or protection
against every concurrent write-and-restore interleaving. Finite observation and
the documented frozen-binder directory-alias compatibility limitation remain.

Readiness, activation, execution authorization, proof acceptance and
`full_port_complete` are false. Actual observer and terminal anchors remain null.
Only this independent review packet is sealed; no source authorization or actual
observation has been created.
