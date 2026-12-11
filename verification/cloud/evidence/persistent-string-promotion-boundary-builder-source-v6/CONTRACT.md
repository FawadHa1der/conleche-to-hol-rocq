# Inert V6 boundary materializer source

This packet changes the reviewed V5 materializer only for the V11 source migration and V6 output generation. It is source work, not a completed preparation, gate, process scan, archive review, compiler run or kernel audit.

The source contains two deliberately unresolved SHA fields: `SOURCES.source_root` and `SOURCES.source_peer`. `prepare` validates those two descriptors before constructing `Memory` or touching caller data. The draft therefore rejects at entry. After the independent and root V11 source reviews are frozen, finalization may replace only those two `None` literals with their exact SHA-256 values. A changed function or any additional assignment requires a new review. Source review still grants no runtime scheduling authority.

All 31 original definition names remain. Exactly three definitions change: `retained_pure_functions`, `source_closure`, and `prepare`; the other 28 remain byte-identical. `Memory`, `RetainedSnapshot`, `prepared_snapshot`, `materialize`, resource policies, finite input caps, archive handling, observed-input closure and gate-validation code are conserved. `OUTPUT` changes to `persistent-string-promotion-boundary-bindings-v6`; the selected plan, guard, outer, helper, migration and source-review descriptors change to V11.

The existing AST selector compares every assignment, function and class in the standalone migration with the corresponding nodes embedded in both guard and outer. The V11 migration itself retains the entire frozen V10 prefix. No generic version fallback or shortened predicate is introduced.

`prepare` obtains the original Loop provenance and new Pool provenance on the unwrapped `Memory`. Only the old V7 base-source closure receives both historical views: outer Loop over inner Pool. The new current-recipe verification receives the unwrapped `RetainedSnapshot`; canonical Pool `51671305` and Loop `9b8dff6f` remain physical current-source reads. Current root-review `checked_files` also remain physical inputs, with no old canonical labels inserted into the current map.

History construction continues to use `binding.recorded_utc` and `Memory.add_history`, writing the generated descriptor under the V6 output path. A separately root-issued historical support record is not substituted for this generated history and is not expected to have identical bytes or timestamp.

The source tests authenticate finite Python/JSON source documents, check definition conservation and shared AST selection, and exercise deliberate early rejection with a throwing `Memory` replacement. They do not instantiate the real `Memory`, invoke complete preparation or read proof payloads, canonical proof source, archives, live processes or kernel artifacts.

`execution_authorization=false`, `compiler_launch_authorized=false`, `proof_acceptance=false`, and `full_port_complete=false`.
