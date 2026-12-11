# Independent source review: Std_exit and canonical runner inputs

Reviewed exact binder source
`7fbbfd129e9414807b43505273c55d300b681a18599e5bab7497244046020eb3`
and runtime consumer source
`79b224947e5021dc683991482451b7948447ec89d8d636dc683e8681023837e9`.
The frozen binder remains `cbc7ef95bd771b174517d5e3567f16745d09ffbfc9711991dc2d4bf95a1c5131`.
The candidate passes this source review. This is not root activation, a positive
production binding, actual metadata, a Linux proof replay or proof acceptance.

The independent suite ran21 pure checks successfully. It extracts selected AST
definitions without importing operational modules. Fixture provider rows,
process/resource rows and ordinary receipt bytes are explicitly fictional.
They exercise the source predicates and do not authenticate installed bytes.
The repository toolchain-frame JSON was read as metadata only; no referenced
native payload or process was accessed. No OCaml/compiler/HOL job ran.

## Complete normal-link order and initialization timing

Pinned OCaml5.4.1 `bytelink.ml` (`ed1af3d26bdf267044ede1f277f5a112243e34981dad520f6e5a5a86d540d9f5`)
prepends `stdlib.cma` and appends `std_exit.cmo` for the exact ordinary link mode
used by the unchanged source recipe. `std_exit.ml`
(`294f8a8187b8bcadd3e4bb8edd968400f2fdf16005d0af7632d768f88d25c1da`)
contains `let _ = do_at_exit()`. The complete linked order therefore includes
that standard epilogue after the final explicit bootstrap object. The candidate
requires exact standard paths, origins, kinds, units, full ordinary-CMO segments
and complete `stdlib + explicit inputs + Std_exit` segment order. It neither
omits the epilogue nor silently moves it before bootstrap.

Byte Dynlink's `fold_initial_units` derives initial implementation membership
from the static global map and CRCS data. `Dynlink_common.default_available_units`
builds the main-program set from those implementations; `all_units` returns its
union with dynamically loaded units. Thus registry membership can include the
currently paused bootstrap and the later Std_exit before their initializers
finish. The candidate correctly retains both in the full registry while removing
both from the globals available to the35 dynamic loads. Required-initializer and
global-read checks remain mandatory for every unit and for the exact dynamic
order. Interface CRC/import checks are unchanged.

The baseline executes Std_exit after bootstrap returns; proof/terminal children
may separately execute `Stdlib.exit` and its at-exit callbacks. The new predicate
does not equate registry membership, callback execution and module initialization
completion. It forbids dynamic references to the uncompleted bootstrap and the
unrun standard epilogue unit regardless of registry membership. Actual termination,
callbacks and process states still need the unchanged runtime capture/audit.

## Exact runner input projection with complete alias evidence

The unchanged `linux_job.run` resolves every supplied input path and forms its
receipt input map from canonical paths. Repository frame `057ea1d8` describes
9733 toolchain files including five aliases; `bin/ocamlc` resolves to
`bin/ocamlc.opt`. Comparing that runner map directly to the lexical artifact map
would reject the required frame. The new pure projection matches the runner's
behavior while requiring the canonical target itself as an explicit same-hash
input. Missing, nonregular, unbound or inconsistent targets refuse.

All three call sites receive the path map from the unchanged full
`validate_observations` result. The complete lexical file map, intermediate
symlink text/identity, canonical identities, ancestor closure, before/after maps
and recursive membership roots remain in the artifact bundle. No alias evidence
is replaced by the projection. The independent tests cover a complete two-link
chain, omitted intermediate identity/membership, changed alias observations,
false targets, directory-alias inventory-root rejection, and raw ordinary
request/receipt bytes. A correctly canonicalized fictional receipt passes V2
and fails V1; a lexical receipt masquerading as runner output fails V2. Complete
log hashes, exact command/executable and resource policy remain checked.

All unchanged binder functions are AST-identical, including observation, native,
clock and audit functions. The full entry differs only at its three receipt
calls, which supply the validated path map. The new full runtime consumer is
byte-identical except for its direct import of the new binder. Its requirement
for concrete external origin/capture anchors and its false acceptance flags are
unchanged. The unused historical helper `provider_closure` is not called by this
binding path and confers no alternative acceptance route.

## Limits

Actual source/toolchain/native origin, exact metadata extraction, complete
catalog membership, bounded39-job execution, runtime capture/outer terminal,
definition correspondences and final recursive audits remain outstanding.
Finite identity checks do not establish atomicity against write-and-restore.
No fixture supplies a positive production origin bundle. This source clearance
does not change readiness, execution, activation or proof acceptance.
