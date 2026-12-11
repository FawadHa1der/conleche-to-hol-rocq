# Stable intended public interfaces, held source

`create_owner(physical_pins, physical_buffers)` reads the fixed policy bytes from the supplied physical buffers, authenticates policy and complete physical pin/buffer equality, requires the fixed physical baseline, and creates one shared owner. Source constants will pin the final policy/verifier bytes before source freeze. `make_provider(owner, verifier_source_bytes)` authenticates the exact pure verifier source and refuses a poisoned, active or scope-owning owner. Neither function reads a file or accepts an arbitrary callback.

`owner.accounting()` returns JSON metadata: physical file count/bytes, permanent index reservation, active work reservation, active derived whole reservation, current total charge, poisoned flag, and active operation/scope names. It never exposes a derived buffer. No reset method exists.

`provider.whole_file(operation_tag, path, sha256)` accepts only the two exact policy descriptors and one of `historical.checked_map`, `retained_guard.file`, or `materializer.historical_map`. It returns a JSON object with schema, operation_tag, logical_ref, bytes, ordered_parts_verified=true, concatenated_whole_digest_verified=true, current_filesystem_identity=false, usable_as_origin=false, proof_acceptance=false, and full_port_complete=false. It hashes the actual provided part bytes and does not materialize the whole.

`provider.open_g7_map(operation_tag, source_ref, logical_map)` first checks the complete canonical map hash/count, exact source record and field/derived authority, and full G7 archive validation. Unknown or mismatched inputs raise; they never fall back. Its result is a single live `DigestScope`:

- `scope.represented_refs`: read-only path→SHA view for the exact represented subset of this validated map. The view is valid during the live scope; finish invalidates/clears it.
- `scope.file(path, sha256)`: visits one represented obligation exactly once and returns JSON historical archive-member digest metadata. No raw/doc/read method exists.
- `scope.finish()`: requires every represented obligation visited, returns a JSON coverage summary, clears the derived scope index, and closes the scope. Unvisited/duplicate/mismatched obligations poison the shared owner and retain its charged state.

The caller iterates its unchanged full logical map: represented pairs use scope.file, while every other pair uses existing physical or explicitly reviewed HOL-whole logic. All existing logical comparisons and counters remain before the scoped check.

`provider.fixed_post_replay(capsule, physical_captured_refs, logical_captured_refs)` is closed to the exact historical post capsule, complete captured-map digest and unchanged35d7 validator. The physical map must equal the logical map minus precisely the failed HOL whole path. It creates a private captured map from authenticated physical bytes, inserts one real b''.join reconstruction, executes the fixed validator, checks/copies a bounded JSON-only result, removes the derived entry, and releases only on normal success. Its result is the unchanged validator's JSON metadata, never a reader or byte object. The existing helper performs its unchanged equality check against the retained validator result.

All whole/map/replay failures poison the shared owner. If reconstruction occurred, the same bytes object and full reservation remain charged, including when a caller retains the exception/traceback. Every new operation, scope and replacement provider on that owner refuses. Normal release requires the fixed callback to have returned JSON metadata and the only private captured-map entry to have been removed. Inputs.raw and MAT Memory never receive derived whole bytes in their caches or physical maps.

Provider accounting covers its own phase: physical retained buffers plus active derived whole plus bounded index/work. Final admission must separately bound the maximum of capture join (currently a145,236,068-byte largest physical leaf), provider replay, second-pass streaming, and full-journal/metadata encoding phases. No global16MiB workspace assumption or final-feasibility claim is made.
