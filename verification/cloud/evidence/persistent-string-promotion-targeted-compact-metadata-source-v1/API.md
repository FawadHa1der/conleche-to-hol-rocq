# Held targeted compact metadata API

`compact_metadata_bytes(value)` returns sorted compact JSON, with separators `(',',':')`, `allow_nan=False`, the existing default ASCII escaping, UTF-8 bytes and exactly one newline. It does not change the existing `encode`, `envelope`, `save` or journal functions.

`save_compact_metadata(path,value)` requires the exact argument spelling in `COMPACT_METADATA_ARGUMENTS`, before any I/O. It uses the existing fixed `COMPACT_METADATA_ROOT` to form the destination. Capture/writer supply their three existing absolute Path arguments. Boundary supplies the unchanged literal `physical-capture.json`. It preserves exclusive binary open, one full-byte write, flush, fsync, context-manager close and a SHA256 descriptor over exactly the emitted bytes. It creates no directory and issues no authority.

The three held candidate snapshots add this identical two-function fragment and two role-specific globals. Only seven existing `main` call function names change: capture3, boundary1, writer3. Every inherited non-main definition is byte-identical. All other AST nodes, call arguments, source constants, counts, byte caps, source clearances and predicates remain unchanged.

`build.transform(role,baseline_bytes,fragment_bytes)` authenticates one of the three pinned baseline sources, derives the exact seven-target transformation, verifies definition and full normalized AST conservation, and returns source bytes plus derivation metadata. The builder's main writes only exclusive files in this packet's `candidates` directory. These retain historical operational path literals for comparison and MUST NOT be executed. Root integration must use separately reviewed successor source/path/hash bindings; this packet does not publish operational source files, capsules or requests.

Allowed artifacts are input-inventory.json, declared-input-refs.json and checked-input-refs.json for capture/writer, and physical-capture.json for boundary. Journals remain their existing compact newline format. Outcomes, history, preparation results, gates and all other artifacts keep their exact existing serializers.

Semantic inventory/map/physical-report consumers still authenticate actual SHA descriptors and every existing row/identity predicate. The known byte-equality checks for history/preparation/gate, journals and tool stdout are unaffected. Final integration must bind new source/output hashes and the complete future physical map. Historical files are never rewritten.

This is a full in-memory encoder, not streaming JSON. It still creates JSON strings, a newline-concatenated string and encoded bytes with transient overlap. It reduces fresh artifact size but proves neither a total heap/RSS bound nor final2GiB phase feasibility. All execution/proof/full completion flags remain false.
