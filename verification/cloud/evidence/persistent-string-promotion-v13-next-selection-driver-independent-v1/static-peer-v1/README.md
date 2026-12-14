# Standalone driver extraction and ledger analysis

Observed source `driver.draft01.py` has SHA256 `aa4cd4168912fed092d74d610d6ede943490f9fbebd482fda865981a2d040eaf` and 16,725 bytes. This packet reports a source-only read and AST comparison; it does not import or execute the builder or issue clearance for an emitted driver.

All 21 definitions and all nine top-level constants match the reviewed full draft03 exactly at the normalized AST level. The static stage also matches the frozen static source. The only generation APIs are `build_static` and `build_driver`. Binder, capture-builder, and resolved-declaration generation/validation entry points are absent. Future binder/capture slots retained in fixed constants support output exclusions; they supply no generation or runtime execution path in this source.

The declared-pin ledger rejects conflicts between review maps, declarations after authenticated reads, and reads after declarations. Registration calls only canonical pin validation and consistency checks, and writes only the declared ledger. It neither reads declared payloads nor adds them to the authenticated-read map or selected inputs. Exact planner review maps remain the three concrete static pins. The driver transformation preserves all source outside D, TEMPLATE, and FIXED assignment values, and changes only the three planner descriptors within FIXED.

`analyze.py` reads exactly three reviewed/comparison source files and writes the analysis report. The full draft03 is offline comparison provenance, not selected runtime authority. `analysis.json` records per-definition and per-constant AST hashes, call inventory, source hashes, and precise ledger semantics. Actual AST-only run `dbae4b` exited 0; its tool return is preserved verbatim. No source, generated output, consumer, provider, filesystem census, or actual command was executed by this review.

No blocker was found in this extraction scope. Parameter tests and concrete emitted-driver review are separate. All runtime authorization, proof acceptance, and full-port completion claims remain false.
