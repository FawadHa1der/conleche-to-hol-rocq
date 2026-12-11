# G04 normal-link epilogue and canonical runner-input successor

This additive source packet preserves frozen binder `cbc7ef95` and its runtime
consumer `f97fbb5f`. It implements two concrete source compatibility repairs.
There has been no compiler, native payload, process, runtime, archive or proof
execution. Fictional provider tests are parser/contract cases, never actual
Linux metadata. All readiness, activation, execution and acceptance remain false.

## Full link order and initialization timing

The retained exact OCaml5.4.1 `bytelink.ml` source appends `std_exit.cmo` after
all explicit objects in the recipe's ordinary link mode. `stdlib/std_exit.ml`
is exactly the standard `let _ = do_at_exit()` epilogue. The unchanged recipe
places bootstrap last explicitly, then OCaml appends this standard object.

The successor therefore requires the complete baseline order to end with
`[Native_dynamic_restore_stage2_linux_baseline; Std_exit]`. It requires exactly
the ordered standard providers `stdlib.cma` and `std_exit.cmo`, both at the
selected standard-library paths with toolchain origins. The epilogue CMO must
provide exactly `Std_exit`. The final explicit object must be the fresh bootstrap
CMO. Complete segment order is exactly standard library, all unchanged explicit
arguments in order, then standard epilogue. Every ordinary object remains fully
covered; complete interface/import CRC, globals, primitive, code-container,
actual CODE/SYMB/linkage and dynamic35 checks remain required.

The inspected bytecode `Dynlink.fold_initial_units` obtains initial membership
from the executable CRC/global maps; `Dynlink_common.all_units` returns these
main-program names plus public dynamically loaded names. Registry membership
is therefore distinct from execution having finished a module initializer.
When the host pauses inside bootstrap, bootstrap has not reached its final
SETGLOBAL and the later standard epilogue has not run. The successor explicitly
removes both from the available initialized globals before checking every
dynamic unit's actual global reads and required initializers. Full ordered
linked membership still includes both. No at_exit execution, actual registry
count or runtime terminal is inferred from this source argument.

The normal main program executes Std_exit only after bootstrap returns; the
forked proof path calls `exit`, whose semantics and terminal behavior remain
subject to the unchanged actual runtime protocol. No control template or
shutdown/reaping operation is changed by this packet.

## Exact ordinary input projection with complete alias evidence

The immutable toolchain frame
`verification/cloud/hol-remaining100-toolchain-frame-v1.json`, SHA256
`057ea1d88db78266b2e75b0ff5e0e100036ab74c1a8c5995a1f677221863d7aa`,
contains9733 selected files and5 aliases, including `bin/ocamlc -> ocamlc.opt`.
Those are repository metadata facts, not fresh native-file observations.

Unchanged `linux_job.py` resolves each input path before recording its input
hash map. The previous binder compared that canonical map against all lexical
artifact paths and thus could not represent the pinned aliases exactly.
`canonical_runner_inputs` now derives the exact runner map from the complete
authenticated observation paths. Every lexical input stays in the artifact
bundle, every canonical target must itself be an explicit same-hash input, and
each target must be observed canonical and regular. Conflicting hashes, missing
targets, unobserved aliases, directory inputs and invalid resolutions refuse.
The executable's lexical-to-canonical binding is checked explicitly as well.

Only the receipt input-map comparison uses this projection. The full artifact
map, complete initial/growing input chain, recorded lexical/canonical/intermediate
identities, alias text, complete inventory roots, toolchain-frame equality,
actual raw observer stdout and runtime mapped-file obligations remain unchanged.
Directory-alias inventory roots still refuse. No alias evidence is erased to
make the map compare equal.

## Conservation and source consumers

All unchanged binder functions are AST-identical. The only existing changed
functions are `provider_relation`, `bind_linkage`, `pure_job_receipt`, and the
three call sites in `validate_binding_bundle` that supply its already validated
complete path map. One new pure projection function and the `Std_exit` constant
are added. Root/auditor/toolchain/control pins, old axioms, exact quotations,
resource policies, all39 clock receipts, actual observer requirements and all
146/37/46/R0+35 obligations are retained.

The additive `hol_stage2_linux_receipt_v2.py` changes only the binder import;
all other consumer bytes remain exact. The old source helper's unused generic
`provider_closure` is not invoked by this concrete binding path and remains
frozen; the actual recipe constructor is unchanged. No production import path,
frozen source, dispatch or gate has been replaced. Actual root selection must
bind the exact successor source bytes and complete artifact closure.

Author checks:27 pure regression/conservation tests passed, actual tool chunk
`448ba3`, exit0. They demonstrate the old normal-link refusal and the corrected
finite relation, preserve missing/changed-provider refusals, and reject reads
of the two uninitialized tail units. They do not establish a successful actual
origin bundle, native layout or proof replay. Independent review is separate.
