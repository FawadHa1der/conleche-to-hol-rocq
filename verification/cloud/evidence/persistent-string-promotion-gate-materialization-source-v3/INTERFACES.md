# Gate-writer V3 source generator

The generator is ready for the frozen MAT6 root source-review digest. It does not create writer source while that digest remains null. `source-parameters.template.json` records the fixed new paths and explicitly unresolved hashes; it is not an actual root request or scheduling authority. No final writer packet is frozen yet.

The transformation changes exactly fourteen global assignments from writer V2 `952e2ccb`. All 32 definitions, including full first and second physical reads, final leaf and ancestor identity checks, strict input-map construction, terminal attestations, chronology, existing-history comparison, late issuance and exclusive gate write remain byte-identical. Per-leaf 256 MiB, total 2 GiB and 8,192-input caps remain unchanged.

Static prerequisites are MAT6 source `ad1f2a7f`, its final independent/root source reviews, the unchanged exact-buffer loader, and V11 guard template `9ba19598`. The generator reads source and source-review metadata only. It never reads proof objects, canonical proof sources, selected runtime payloads, archives or live process state.

The future selection is `persistent-string-promotion-boundary-selection-v7-draft/boundary-bindings.draft.json`. Its descriptor is carried by the later boundary capsule and is not hardcoded as accepted. Preparation output is `persistent-string-promotion-boundary-bindings-v6`. The capsule, independent boundary report, preparation acceptance and boundary acceptance are the respective V6 paths in the parameter template. Their hashes remain null until actual completed runs and root reviews establish them.

The writer uses fresh attempt `persistent-string-promotion-gate-materialization-v6`, root request `persistent-string-promotion-gate-materialization-root-request-v6.json`, and retained actual collection directory `persistent-string-promotion-gate-materialization-root-launch-v6`. It does not reuse the consumed V5 attempt or gate. The generated command template keeps the writer SHA in both loader handoff positions and only the root-request SHA unresolved. The guard template is copied byte-for-byte from V11 and selects only the V6 gate path.

The terminal contract keeps per-poll `recorded_utc` mandatory. The separate historical archive64642 exception does not change this writer's collection protocol. Actual writer start, every poll and final return must be retained exactly. The post-writer helper and its V6 current-base projection remain separately owned and reviewed.

After MAT6 source reviews are available, create an additive resolved parameter JSON and run `build-source.py` with its path. The generator checks the exact review/source joins before writing new source and inert templates. Independent and root review of that generated packet remain required before any physical capture or writer execution. Future actual hashes do not become generator or source-review prerequisites; they are independently validated by the existing runtime phase.

`execution_authorization=false`, `compiler_launch_authorized=false`, `proof_acceptance=false`, and `full_port_complete=false`.
