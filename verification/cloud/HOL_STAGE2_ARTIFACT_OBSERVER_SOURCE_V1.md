# G04 bounded artifact observer — additive source candidate

This packet implements the readonly artifact-observation algorithm required by
the frozen 265-input binder. It does not invoke that algorithm on real project
or toolchain artifacts. Its production `_OS` class is excluded from the 17
in-memory test cases. A separate root-authorized suite uses actual `_OS` methods
only on exclusively owned disposable synthetic files, under a syscall guard;
the CLI unconditionally refuses activation. Actual artifact observation and receipt
anchors remain null; readiness, execution authorization, activation, proof
acceptance and `full_port_complete` remain false.

The private algorithm accepts a strict closed catalog of absolute file paths
and bounded recursive inventory roots. It produces the existing exact
`hol_stage2_complete_artifact_observations_v1` document: full `files`, `paths` and
`trees` maps before and after, the fixed observer receipt member and the finite
observation scope. Catalogs are sorted, duplicate-free and ASCII; filesystem
root inventory and `/proc`, `/sys`, `/dev` resource/special trees are refused.
No process, resource, native-library-map, lock, compiler or metadata-reader
operation exists in the observer's syscall surface.

Each leaf and ancestor has captured lstat identity. Symlinks have literal
readlink data and bounded resolution through captured intermediate paths.
Regular files and symlinks must have one link. Directory size and timestamps
are intentionally omitted, as required by the frozen binder; directory inode,
mode and link count remain bound. Special files are rejected before any byte
open. Inventory names must fit the binder's restricted relative-name grammar.

Canonical files are opened through an anchored directory-FD walk, using
read-only, nonblocking, close-on-exec, no-follow flags and directory-only flags
on every ancestor. fstat must match captured identity before bytes are read.
Streaming hash reads must match the captured byte length, stay within declared
source limits, and retain the same identity afterward. All descriptor paths
close on normal return or error. Hashes are computed only for catalog files;
other regular inventory members receive identity/membership observations.

Each pass inventories roots, hashes requested files, closes the complete
lexical/canonical/intermediate ancestor identity set, rechecks those identities,
and finally repeats complete membership traversal. The two complete passes must
agree. This ordering detects additions that leave directory inode identity
unchanged. It remains finite observation, not an atomic snapshot or protection
against every concurrent write-and-restore interleaving.

Source limits are explicit: an 8 MiB catalog; 50,000 requested files; 256 roots;
50,000 captured paths with at most 16 MiB total path text; 100,000 inventory
entries per pass; 2 GiB per regular input; 64 GiB of read bytes per pass; and
1 MiB streaming chunks. Names and paths are bounded at 255 and 4096 ASCII bytes.
These are refusal bounds, not a measurement of current storage or a promise
that an actual catalog will fit the fixed ordinary-job time/RSS policy.

## Frozen265 compatibility limitation

The frozen binder requires each lexical artifact path to be covered by a
complete inventory tree whose root's lstat kind is directory. A directory
symlink cannot itself serve as that root. A fictional `/alias -> /sample`
containing `/alias/a` demonstrates the refusal. The observer does not broaden
the inventory to `/` or silently substitute the canonical path for the lexical
artifact identity. Nothing here establishes the layout of the actual Cloud
installation or its ELF interpreter paths.

If a future actual catalog cannot satisfy that condition, a separately reviewed
binder successor would need a bounded correspondence between lexical and
canonical inventory roots, full literal/intermediate alias and ancestor
identity, exact complete membership in the canonical directory, and exact
projection back to lexical input paths. It must preserve complete admitted
interface-search membership and later actual mapped-file checks. This packet
does not change any frozen265 code or relax that rule.

## Activation and remaining prerequisites

The current algorithm receives explicit catalog bytes. A future separately
reviewed activation adapter must implement the frozen `--catalog` command
interface, read its bound catalog through the same bounded readonly identity
checks, join the catalog's initial identity/hash to the complete observations,
and emit only canonical document bytes. It must remain under the unchanged
ordinary `linux_job` shared lock and limits, with its complete input/source
closure, authenticated native/interpreter origin and raw terminal receipt.
The closed CLI cannot be bypassed by an approval flag in this packet.

Metadata extraction, generation-clock production, confirmation of exact
preprocessor search scope, additive runtime capture/outer collection, actual
origin/provider/terminal observations, root source clearance, definition and
registration correspondences, and final recursive kernel audits remain
separate prerequisites. The earlier 73/152/265 source inputs remain unchanged.
Own tests and independent review have separate records; fictional data never
enters a positive production origin bundle.

The owned-file adapter suite permits only the temporary synthetic root and the
`/` and `/tmp` identities needed for anchored descriptor traversal. Directory
enumeration and byte reads cannot leave that root. It exercises real readonly
FD opens, fstat, readlink, stream reads and closes, along with kernel no-follow
and directory-flag refusals, a synthetic hardlink/FIFO and a changed symlink.
An external synthetic symlink target is refused by the guard before a syscall.
These tests do not exercise the unguarded production entry, real catalog
construction, the future CLI/catalog-ingress adapter, large installation
performance, current native origins or the final ordinary-job receipt chain.
