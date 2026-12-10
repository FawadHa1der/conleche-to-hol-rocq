# G04 artifact observer catalog adapter — source candidate

This standalone additive source implements only the frozen265 six-argument
observer command: `[interpreter, -I, -B, source, --catalog, catalog]`. The cleared
V2 observer and its root review remain unchanged. Every V2 function, class and
constant is byte-for-byte AST-identical except the new source's `activate`;
three functions add catalog ingress and command parsing, and `sys` is the only
new import. The new executable source may be staged byte-identically at a root-
selected canonical source path. It does not import an unbound local helper.

## Bounded ingress and exact output

The adapter validates the exact command shape and all three absolute input
paths before I/O. Catalog, source and interpreter paths must be distinct. The
catalog must be canonical, single-link and regular; a leaf or ancestor alias,
special file, hardlink, empty file or size above the existing 8 MiB catalog cap
refuses. Its bytes are opened through unchanged V2 anchored no-follow directory
descriptors. The read is bounded by both captured size and the catalog cap,
checks complete length and fstat identity, then closes the descriptor and
rechecks the catalog and all captured ancestors. No content is read through an
unchecked ancestor alias.

The strict existing catalog parser then checks schema, sorted unique files and
roots, finite scope and all limits. It must select the catalog itself, the
invoked source path and interpreter path. Catalog contents list paths only, so
including the catalog creates no hash cycle. Invalid ingress or missing CLI
inputs never reaches the full observer.

The adapter calls the entire unchanged `_observe_with_ops` exactly once, keeping
its full first and second passes, byte hashes, complete identity/alias maps,
recursive memberships and all final guards. It then requires the catalog hash
in both observations to equal the bytes actually parsed at ingress, and every
initial catalog/ancestor identity to match both complete maps. A catalog changed
after parsing cannot select one scope while reporting the hash of another.

Only after all checks pass does the CLI write the existing five-field canonical
JSON document and flush stdout. No wrapper, marker, status or authority field
is added. The entry checks isolated `-I -B` interpreter flags before observation.
Any read, validation or output error propagates to a failing command; a partial
stdout write is not success. Source fixtures invoke this entry only with fake
`sys`, fake filesystem injection and an in-memory output buffer. No real CLI
subprocess or production observer run has occurred.

## Binding to the unchanged ordinary runner

The future actual source-review record keeps the exact nine-field
`hol_stage2_artifact_observer_source_review_v1` shape. Its source member names
the actual staged source bytes and the fixed reviewed hash. Its six arguments
must match the actual `linux_job` request and receipt. The source, interpreter,
catalog and complete artifact set must all occur in the ordinary input map;
the canonical interpreter must also occur if its command spelling is an alias.
The observer catalog is exactly that artifact path set, with complete bounded
membership roots. The binder still checks the actual interpreter's origin,
all complete input bytes, command shape, source review and complete log equality.

The runner remains `linux_job.py` at
`d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6`.
No runner, supervisor or receipt schema changes are made. The actual ordinary
observer job retains a 1 GiB sampled process-group RSS cap, 7 GiB reserve,
30-second deadline, shared `/workspace/.proof-linux/proof.lock`, and no declared
output files. Its entire canonical document is stdout/`command.log`. Complete
request, admission, samples, final-memory, log and terminal receipt must remain
bound; external tool start, every poll and final exit must be collected by root.
Printed JSON alone cannot confer actual terminal or proof acceptance.

The inert command template leaves actual interpreter, source, catalog, cwd and
input map null until root chooses the layout and authenticated native origin.
The inert nine-field review template does not assert source clearance or actual
inputs. These are source templates, not issued requests. No new approval gate,
runner layer, resource policy or acceptance vocabulary is introduced.

## Tests, compatibility and remaining work

The final author suite runs 30 applicable preserved observer cases directly
against this successor and 22 new ingress/CLI cases, including four guarded real
owned-`/tmp` catalog cases. Three earlier tests about the deliberately closed V2
CLI or its old import list are inapplicable; new shape, isolation and source
conservation cases cover the changed boundary. The original V2 tests and evidence
remain untouched. All 52 cases pass; the earlier 48-case pass is also retained.

Real fixture IO is restricted to the owned temporary root plus `/` and `/tmp`
directory identities and descriptors. Enumeration and byte reads stay inside
that root. Model tests cover invalid ingress, missing self/source/interpreter,
alias and special-file refusal, short/growing streams, identity changes, changed
catalog bytes after parsing, exact output and failed/short writes. These are
finite source checks, not observed toolchain or production artifacts.

There is no binder relaxation. Complete admitted interface-search membership,
lexical/canonical/intermediate alias identity, runtime mapped-file checks, and
the frozen directory-alias-root refusal remain. No actual layout has established
that a binder successor is needed. Source caps do not establish that a real
inventory fits 1 GiB/30 seconds; that remains an actual admission/trial question.
Finite before/after observations still do not establish atomicity.

Actual catalog selection, native/interpreter/source origin, root execution
instruction, the full ordinary job and exact tool terminal remain absent.
Metadata/clock producers, runtime capture/outer collection, definition and
registration correspondences and final recursive kernel audits remain open.
Source status is unready until review; actual anchors stay null and execution,
activation, proof acceptance and `full_port_complete` remain false.
