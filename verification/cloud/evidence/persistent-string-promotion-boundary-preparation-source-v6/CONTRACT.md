# Capture V6 source scaffold

This is an inert source generator. It does not authorize or perform capture,
materialization, process scans, proof work, or compiler execution.

`PARAMETERS.pending.json` deliberately leaves five unresolved values null: the
selection binding hash, selection root review hash, materializer root review
hash, exact selected input count, and exact stat-only byte census. The final
materializer source is pinned to `ad1f2a7f...`. Root-approved selection paths
use selection V7 draft and selection root draft review V6. Do not infer final
counts from a preliminary selection. Retain the pending file; write complete
parameters to a new owned file once root supplies the final descriptors.

`PARAMETERS.selection-root-pending.json` records the subsequently supplied
binding `e1a168fd...`, 7,570 inputs, 1,638,318,523 stat bytes, and materializer
root source review `e36f17b3...`. Only its selection root review hash remains
null. These parameters still cannot generate a source. The original pending
file remains as the input used by the 51 source/fictional checks.

The subsequent selection review found a metadata report exceeding its retained
metadata size bound. Selection correction is being handled additively without
raising that bound. Treat `PARAMETERS.selection-root-pending.json` and the
acceptance scaffold's current pending selection descriptors as historical;
they may be superseded. Do not emit capture source until the corrected final
selection and its root clearance are supplied. Preserve these pending files
and write resolved parameters to a new file.

Final resolution: the oversized diagnostic was outside the immutable selection
and was reconstructed from 15 bounded parts with the same hash. Root selection
review `e0de3830...` cleared the unchanged `e1a168fd...` binding and census.
`PARAMETERS.resolved.json` binds that concrete clearance. The generated capture
source and acceptance candidate remain unexecuted; their root request, actual
terminal collection, actual outcome, and authority remain unissued.

The generator refuses unresolved values before reading the binding or reviews
and before creating any generated source. It validates explicit retained
metadata only. It does not dereference, hash, or stat binding input payloads.
It preserves all 25 function/class byte segments and ASTs in capture V5
`prepare.py` (`17f8d481...`) and the remaining module AST. Exactly 13 assignments
change: SELF, ATTEMPT, DEST, REQUEST, RUNNER_REVIEW, BINDING, BINDING_SHA,
MATERIALIZER, MATERIALIZER_SHA, MATERIALIZER_REVIEW, MATERIALIZER_REVIEW_SHA,
EXPECTED_FILES, EXPECTED_BYTES.

Fresh generations are physical attempt V7, root launch V7, root disposition
V7, and boundary bindings V6. Every physical identity/ancestor check, complete
first and second read, final identity census, exact pure materializer return,
failure journal, and exclusive output check remains unchanged. The source
loader remains byte-exact, including its nine-argument handoff and duplicate
source hash in argv[6] and argv[7]. argv[8] remains null until a root request is
issued. Terminal polls still require recorded_utc; no untimed adapter applies.

Selection root review is source-generation evidence, not a new field in the
runtime request's unchanged ten-field schema. The generated runtime request
also leaves its issuance timestamp and runner source review hash null. Root
must review the concrete generated packet before any actual capture request.
No source freeze is emitted by this scaffold. All proof/completion flags stay
false. Source tests generate only in-memory fictional candidates, never an
actual prepare.py or launch command.
