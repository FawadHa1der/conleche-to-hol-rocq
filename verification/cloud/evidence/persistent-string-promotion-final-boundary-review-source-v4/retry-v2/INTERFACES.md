# Additive driver V4 generator retry

The original V4 generator `bf80692f…`, its 104 fictional checks and exact failed
source-generation return `827f83` remain unchanged in the parent directory. Its
main loop reused the parameter variable name for a descriptor, so the call to
`render` rejected the descriptor as an invalid parameter object before writing
any candidate source.

`build-source.shadow-corrected.py` changes only that loop-local variable and its
two uses. `build-source.py` additionally selects the capture retry: preparation
source/root review V7, physical attempt/root collection V8, selection V8/root
selection review V7 and acceptance contract V8. The exact contract delta is only
the collection path V7 to V8. Driver output remains source V4, with boundary
capsule/output/root launch V6 and unchanged prepared bindings/acceptance V6.

The closed source deltas are recorded in `generator-delta.json`. The focused
`test-main-handoff.py` exercises the actual generator main with mocked metadata
reads and stops at `render` before any output write. It reproduces the original
failure and verifies that both corrected versions pass the full parameter
object. Its 31 checks supplement the 104 adapted pure generation checks.

Unavailable retry capture source/template/root-review and selection descriptors
remain null in `parameters.template.json`. Final driver generation is held until
the actual retry source and root clearances are supplied. No prior failed capture
collection or root-selection review is silently reused as current authority.
The former selected root history hash is never inferred as the future prepared
history hash. Full seven-job and 467/42 closure remains the unchanged MAT6 and
driver obligation.

The writer, collector and post sources remain unchanged. Their historical V7
contract context requires the separately reviewed additive V8 source-applicability
record and independent/root applicability clearance to be bound by the future
driver root review and capsule. This source recipe does not grant that clearance.

No capture, scan, preparation, writer, guard, acceptance or proof entrypoint ran.
All outputs in these tests stay in memory. `full_port_complete=false`.
