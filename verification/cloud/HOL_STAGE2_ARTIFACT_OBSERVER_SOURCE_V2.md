# G04 artifact observer V2 — source candidate

This additive successor addresses the three blockers in the preserved independent
V1 review. The original observer `fec9467d620ba754e253fa1b0adfae7c496eb057c38771a8c131ba4efcd85aff`,
its failed review, and the frozen 73/152/265 packets remain unchanged. The new
source is `hol_stage2_artifact_observer_v2.py`; the V1 closed catalog and output
schemas, complete before/after maps, finite limits, and unconditional closed CLI
remain unchanged. This document grants no execution or proof authority.

## Metadata stays anchored

Every non-root lstat/readlink now receives exactly one component and an already
opened parent `dir_fd`. No metadata syscall receives a multi-component absolute
path. The root directory is opened read-only with `O_NONBLOCK`, `O_NOFOLLOW`,
`O_CLOEXEC`, and `O_DIRECTORY`, and receives fstat identity. Each parent component
is captured without following its leaf, must have directory kind, and is opened
with those same flags. The resulting fstat must match the recorded identity
before traversal continues. Symlink metadata is read through the anchored parent
and bracketed by matching no-follow lstat calls.

`raw_identity` accepts only canonical parent paths. `bind` first resolves the
lexical parent component by component, captures the lexical leaf through that
canonical parent, then resolves the complete target and rechecks the parent and
leaf. It records lexical identity without making a syscall through a lexical
ancestor alias. Lexical ancestors, canonical ancestors, intermediate aliases,
literal link text, and canonical targets remain present in the complete maps.
Final identity and membership guards and both complete passes remain required.

Every supplied absolute path requires exactly one leading slash before I/O.
The existing canonical-text and forbidden-root checks then run before opening
even the root descriptor. Absolute symlink text with two leading slashes is
refused. Other symlink targets are resolved component by component; an attempted
`/proc`, `/sys`, or `/dev` component is refused before its metadata access,
including a path that would later use `..` to leave that forbidden tree.

The two descriptor walks transfer cleanup ownership to a verified child before
closing the prior parent. An exception after that parent close therefore still
closes the child. As appropriate for this Linux target, a failed close is not
retried: the original FD number may already have been released. The explicit
fault tests inject an exception after a completed close; they do not claim a
spontaneous kernel failure occurred. Descriptor mismatches, symlink/FIFO swaps,
stream failures, and other refusals retain cleanup of the owned descriptors.

## Tests and limits

The author suite consists of 17 inherited memory cases, 7 inherited guarded
owned-file cases, 9 adaptations of the preserved independent V1 cases, and 8
additional anchor/race/cleanup cases. Adapted prior-review tests are author
regressions, not new independent review. The initial 33-case run and subsequent
8-case run passed. The final combined run is recorded separately. Tests use only
source AST, in-memory models, or exclusively owned disposable `/tmp` files under
a syscall guard. Outside those roots only `/` and `/tmp` ancestor identities and
directory descriptors are admitted. Enumeration and byte reads stay inside the
owned root. No actual toolchain, proof artifact, process, resource, library map,
lock, native origin, or production entry was accessed.

The canonical descriptor observations are finite checks, not an atomic snapshot
or protection against every write-and-restore interleaving. Repeated anchored
walks may cost more than the previous implementation. No production installation
performance, suitable actual catalog, or ordinary-job time/RSS admission has
been established.

The frozen265 compatibility limitation is unchanged: a directory symlink cannot
serve as a complete lexical inventory root. A future actual layout may need a
separately reviewed binder successor binding canonical inventory and lexical
alias identity. This observer does not broaden roots to `/`, relax admitted
interface-search membership, or remove actual mapped-file obligations.

The CLI/catalog-ingress adapter, authenticated native/interpreter origin,
metadata and clock producers, exact preprocessor search confirmation, actual
ordinary-job receipt, runtime capture/outer collector, definition/registration
correspondences, and final recursive kernel audits remain separate. The source
status starts unready with independent review null. Actual observer, job receipt,
catalog and activation anchors remain null; execution, activation, proof
acceptance and `full_port_complete` remain false after source review as well.
