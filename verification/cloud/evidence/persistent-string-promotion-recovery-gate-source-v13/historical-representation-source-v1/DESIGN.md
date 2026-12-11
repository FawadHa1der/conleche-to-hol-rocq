# Held historical representation source API

This component receives immutable, already authenticated physical buffers and their complete physical pin map. Production source performs no filesystem, network or process operations. It does not issue gates, observations, compiler/proof authority, or origin acceptance. Existing physical limits remain 16,384 leaves, 256 MiB per leaf, and 2 GiB aggregate. The fixed policy describes only the accepted G7 archive, 1,528 selected historical digest obligations, and two exact HOL whole descriptors represented by their six existing parts.

## Physical owner and budget

One shared OperationBudget owns the complete retained physical-buffer map and all derived reservations. It checks exact dict/str/bytes types, closed pin/buffer key equality, known required physical baseline membership, leaf/count/aggregate limits, and computes retained byte cost itself. It has no reset/unpoison operation. Every provider, scope and reconstruction on that owner checks the same poisoned flag. A replacement provider on a poisoned owner must refuse.

A whole reconstruction reserves its exact whole length plus a conservative bounded work/index allowance before allocation, then uses one b''.join over the already retained parts. There is at most one active derived whole. No bytearray-to-bytes double allocation and no second whole cache are allowed. Any exception or result/lifetime violation poisons the shared owner and keeps the same derived buffer and its reservation charged for abort. Retained exception tracebacks therefore cannot cause under-accounting. No GC/refcount assumptions determine acceptance.

## Closed historical digest interfaces

whole_file(operation_tag, path, sha256) returns JSON metadata witnessing one of exactly two historical HOL obligations. It verifies each already retained part's full hash, exact ordered48MiB split, part length, total length and concatenated whole SHA256 before returning. It does not materialize a whole and does not return bytes or current filesystem identity. Operation tags are a finite historical-only allowlist. Unknown paths, digests, scopes and representations refuse.

open_g7_map(operation_tag, source_ref, logical_map) accepts one of exactly seven frozen source/map contexts. Each context pins the complete canonical map digest and its exact source record/field or derived-union authority. It preserves every logical map comparison. After full G7 validation, the resulting scope may witness only selected path/hash obligations present in that exact map. It has no raw/doc/current-source/origin interface. Nonselected entries remain physical checks in the caller.

The seven tags are failed48634.declared_inputs, failed48634.declared_raw, archive87576.source_root_checked, archive87576.source_peer_checked, archive87576.root_actual_checked, archive87576.expected_inputs, and failed48634.final_peer_checked. Every selected member has the same archived logical path, digest and length; there are no control aliases or general virtual filesystem rules.

## Full G7 verification

Before any selected digest witness, verify the fixed compressed archive hash/length, both accepted inventory descriptors and equality, all regular/directory metadata and member SHA256 values, exact complete inventory membership without duplicates, a single gzip envelope with CRC/size/EOF and no extra member/trailing bytes, and exact terminal zero padding. A bounded streaming verifier reads every member without extracting files or caching member payloads. Its private generic core is exercised only with owned tiny fictional archives in tests. The public provider binds the real fixed policy and verifier source hash.

## Fixed post replay and lifetime

fixed_post_replay(capsule, physical_captured_refs, logical_captured_refs) is the only byte-producing whole scope. It is fixed to the unchanged post validator SHA256 35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3 and the exact failed HOL whole descriptor. No arbitrary callback is accepted. The provider constructs a private captured map, inserts the real reconstructed bytes, invokes the fixed validator, requires a bounded JSON-only metadata result, removes the derived entry, and releases the active owner only after normal success. The captured map never enters Inputs.raw or MAT Memory caches, and no derived bytes appear in physical pins/files.

On exception or nonmetadata result, the owner remains poisoned and charged, holding the same whole object. The exception can be retained safely; every later scope/provider/reconstruction on that owner rejects. On normal return, the fixed validator's local aliases have ended, its result has been checked and copied as JSON-only metadata, and the private captured entry has been deleted before release. No public generic raw/doc whole API or caller-provided callback can bypass this lifetime boundary.

## Integration and limits

The current post validator and all existing logical comparisons remain byte-identical. Reviewed adapters must explicitly select the two whole historical witnesses and the seven G7 map scopes. Source/preimport maps remain physical. Current694 sources, ORIGINAL583 reuse, receipt JSON and other explicit raw/doc consumers remain physical. The exact final physical selection plus maximum active derived/work allocation must pass the unchanged aggregate cap before use; present arithmetic projections do not establish final feasibility. No actual archive/part/native payload is read by this source-authoring work.
