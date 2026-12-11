# Inert acceptance-source retry for capture V8

This is an additive source-only retry. The frozen capture V6 source packet,
its exact acceptance candidate `49131a55...`, and the failed capture attempt
remain untouched. `derive-scaffold.py` writes only this new acceptance source
directory and verifies the old generator/test inputs before deriving the new
scaffold.

The new generator parses the frozen acceptance candidate but never imports
or executes it. The successor changes exactly 21 literal occurrences:
capture attempt/root launch/root disposition V8, capture source V7,
selection V8 metadata paths/hashes, capture template/terminal hashes,
acceptance contract V8, and the final input count/bytes including one exact
generated history entry. It preserves all four helper function byte segments
and ASTs and every other AST node. Six sessions, 467 leader entries, 42
controls, bindings V6, and root actual acceptance V6 remain unchanged.

The strict terminal validator and full collection checks, exact dispatch,
both complete journals, identity/ancestor comparisons, complete leader and
control vectors, canonical history/preparation bytes, chronology, unchanged
24-field acceptance schema, and exclusive output creation are retained.
The actual helper does not claim an independent payload reread or a new
process-absence observation.

Acceptance contract V8 (`1a115ef7...`) changes only
`tool_terminal_collection_path` from the frozen V7 contract (`f283b7bc...`),
selecting root launch V8. The remaining contract fields and all source-only
authority flags are unchanged.

`PARAMETERS.pending.json` deliberately leaves the new command-template hash,
terminal-contract hash, selection binding hash, selected-history hash, input
count, and stat-only byte census null. Preserve that record and create a new
complete parameter file only after the final reviewed descriptors arrive.
Actual request/collection/outcome fields remain null throughout source
generation. Incomplete parameters are refused before referenced metadata is
opened or any candidate source is written.

The source-only tests use an in-memory fictional two-entry input map. They
parse the derived helper string and never execute it. Fifty checks passed;
the exact tool result is retained. No actual capture, acceptance, selected
payload read, process scan, compiler, proof, or Git operation is performed.
No candidate or freeze has been issued by this scaffold.
