# V11 recovery admission: narrow source-only design

This is a design note, not an implementation, review clearance, actual preservation, or authorization. V10 and every existing generation remain unchanged. Operational source was inspected but not executed. No compiler, proof job, archive or Git operation ran, and no whole failed build or archive bytes were read. The only failed-job inputs inspected were retained finite metadata and the single retained failed-command receipt.

## Exact source identities

Keep the existing historical Loop pair unchanged:

- Canonical historical label: `/workspace/conleche-to-hol-rocq/rocq/AguaLArenaPoolCopy0Loop.v`, SHA-256 `5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f`.
- Physical retained bytes: `verification/cloud/evidence/pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v`, the same digest.
- Its provenance remains the complete failed V4 session 35992, 113 command receipts, exact whole V4 manifest/archive/equal inventories, and independent preservation review. The existing rejected fixture 17581 disposition remains mandatory and cannot become a command job.
- Current canonical Loop digest remains `9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6`.

Add only this historical PoolCopy0 pair:

- Canonical historical label: `/workspace/conleche-to-hol-rocq/rocq/AguaLArenaPoolCopy0.v`, SHA-256 `31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280`.
- Physical retained bytes: `verification/cloud/evidence/pool-copy0-body-reduction-repair-source-v1/before/AguaLArenaPoolCopy0.v`, the same digest.
- Proposed current canonical digest: `51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d`.
- Its new provenance must select exactly failed V5 session 73700, outer exit 1, and all 115 actual command receipts. The retained metadata records 114 passed commands and one resource-stopped command; 689 module markers are 577 reused plus 112 freshly compiled. These are failed-batch progress, not an accepted origin or kernel result.

Before the Pool mapping is available, require the actual root unusable-as-origin disposition, exact failed collection, whole V5 manifest, equal before/after inventories, archive descriptor, successful preservation collection/receipt linkage and independent preservation review. The preservation author identifies the manifest schema as `persistent_string_promotion_failed_generation_preservation_v5`; actual descriptors remain unresolved here. Require the exact inventory members `generation/AguaLArenaPoolCopy0.v` and `controls/workspace/conleche-to-hol-rocq/rocq/AguaLArenaPoolCopy0.v`, their respective staged/canonical paths, file kind, and old digest. Require both corresponding manifest pins. Hash the separate retained-before copy under its own physical path; do not claim it was an archive member unless the actual inventory says so.

## Minimal verifier composition

Preserve all V10 migration functions and their frozen source packet. Add a Pool-only historical reader with the same bounded reader interface. It may redirect only the exact Pool canonical/old-digest pair after the V5 provenance check; every other path passes through unchanged, and an unexpected digest for this historical canonical endpoint fails. It never changes observations, physical pin maps, or caller documents.

Call the unchanged V10 current-V5 verifier with that Pool-only reader, the frozen V10 recovery descriptor, the unchanged historical base descriptor, and original V4 Loop provenance. V10's inner Loop-only reader then handles the original V4 old Loop; its later V5 canonical Loop read uses the real current `9b8dff6f` bytes. Its V5 canonical Pool old read is handled by the outer Pool-only reader. This preserves the complete V4 recipe and V5 migration predicates, rather than replacing them with a digest-only shortcut.

Then verify the new V6 recipe and canonical 694-file closure on the unwrapped physical reader. The source delta is exactly frozen V5 plan/pins to V6 plan/pins with only `AguaLArenaPoolCopy0` changed from `31b28fa5` to `51671305`. Require every other module row, import list, target, path and order unchanged; Loop stays `9b8dff6f`. The two chained migrations imply only those two sources differ from V4. Preserve the historical predecessor object and all unrelated historical base fields while deriving current recipe/request/destination fields explicitly.

A naive combined historical reader around the entire V10 verifier fails: V10's strict Loop selection rejects the legitimate later canonical `9b8dff6f` request. Similarly, passing the new V6 recipe into the old V10 verifier fails its exact V5 schema and delta contract. Do not relax those frozen predicates to work around either problem.

Use exact two-pair historical routing wherever old archive/root-source checked maps still name canonical old hashes. Route by both path and expected digest; preserve all other mandatory physical inputs. Audit the materializer source closure, helper archive-review/input maps and independent preservation checked maps for direct reads. Historical labels must not be merged into a physical input map that already binds the new canonical bytes. The physical observation keys remain the actual retained paths plus the independently checked current canonical paths.

## Actual negative command exit requires a separate narrow repair

V10 `later_history` calls `nat(receipt['exit_code'])` before its status check. Its `nat` rejects negative integers, so the actual V5 stopped receipt cannot pass unchanged.

The exact actual failed receipt descriptor is `/workspace/.proof-native/linux-persistent-string-promotion-v5/evidence/20261211T004428-c1c4fa7826354c8b371eda175837ea/receipt.json`, SHA-256 `65d940393f00dbb895a6f6076244c504dde2bb930718155444ba872529e852ad`. The retained copy records primitive integer exit `-15`, status `resource_stopped`, failure `RuntimeError: wall time cap`, and one stop action `{pid:105627, signal:15, start_ticks:3927349}`. Its leader has pid/pgrp 105627, parent 105205, and those same start ticks. The reviewed command is `coqc -q -R . ConLeche AguaLArenaPoolCopy0.v` under the recorded absolute compiler path. Compile policy remains 4 GiB / 300 seconds, reserve 7 GiB.

The narrowest successor branch admits this exact source-bound receipt within ordinary failed session 73700 and the complete 115-receipt vector, preserving `-15` verbatim. It checks the actual status/stop-action/leader and existing policy/runner/executable/command identity bindings. Retain the old nonnegative branch for every other receipt. Reject booleans, other negative values, negative success, changed receipt identity, changed job/session, absent/mismatched stop action and changed terminal status. Outer failure remains integer 1; do not normalize the command exit to 1 or zero. All old receipt chronology, status equivalence, parent/control membership, leader union, scope and false proof flags remain required.

## History and current recipe changes

The generation5 archive job needs a separately pinned closed collection/template/outcome route once its source package is frozen. V10 recognizes only generation4 full11 schemas/templates, and its preservation receipt function derives `v2` versus `v1` from one fixed root-review hash. Do not send generation5 through that fallback. Preserve the original generation4 route and exact three-field pure-validator specialization. Add only the actual reviewed generation5 schema pair, unique pinned command template, worker/launcher/root/peer bindings, resource policy, four output paths, and complete preflight/recipe/control input union. Do not accept arbitrary generation names, templates, schemas, or exit codes. Null actual sessions remain null and are indexed by exact collection identity; full history still includes every real command and parent/control identity.

Both failed generations must independently remain preserved and `usable_as_origin=false`, including all real failed archive attempts. Whole preservation of V5 does not make its 112 compiled modules reusable and does not supersede V4 evidence.

The V6 source recipe currently has eleven specifically named null actual anchors, adding `canonical_promotion`, and both `failed_v4_generation_reusable_or_accepted=false` and `failed_v5_generation_reusable_or_accepted=false`. Its reuse record has separate `failed_v4_artifacts_reusable=false` and `failed_v5_artifacts_reusable=false`; it does not have V5's old `failed_extension_reuse_authorized` key. Validate these exact successor shapes without altering the frozen source records or inventing actual anchors. Canonical promotion and current physical source matching must be independently established later; the inert recipe's historical pending fields are not an actual promotion receipt.

Require the original partial583 certificate `66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3`, unchanged producer, exact 577/117 ordered reuse/fresh vectors, 694 modules and 6,675 import edges. Compare the complete resource contract unchanged, including source-specific historical exceptions. Preserve compile 4 GiB/300 seconds, recursive audit 4 GiB/3,600 seconds, 7 GiB reserve, shared lock, canonical interpreter, physical Snapshot/BoundInputs and V9 observed-input closure, finite input caps, independent rereads, fresh absence/resources, and the 120-second one-shot dispatch window. Only the new V6 plan/pins/build argument paths and fresh V6 destinations change.

The materializer must select the same exact embedded successor fragment in guard and outer by AST equality, while conserving the unchanged V10 fragment. Source-review descriptors stay null in an immutable draft until independently reviewed and additively finalized; actual history, final boundary review, absence and gate remain separate runtime inputs. No old V5 gate or old absence record authorizes V6.

## Necessary fictional review cases

Cover both valid old-source pairs and each pair's wrong digest/path/provenance, missing V4 or V5 preservation, swapped generation manifests, changed canonical/staged inventory member, forged retained-before membership, any third mapping, backend observation mutation, old canonical versus retained physical keys, V5 Loop9b through composed readers, current Pool5167 through the unwrapped reader, changed second module/import/order/resource/producer/certificate, changed 577/117 vectors, eleven-anchor shape, both failed-origin flags, the exact stopped-receipt branch and its mutations, and generation4/generation5 template/schema/output cross-wiring. These are source/fictional checks only and cannot claim actual admission or proof completion.

`execution_authorization=false`, `compiler_launch_authorized=false`, `proof_acceptance=false`, and `full_port_complete=false`.
