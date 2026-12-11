# Writer V4 pending source generator

The frozen baseline is writer V3 `9847b8bd2c0b364cb9a1580fa7aa763074f0eec42aa5d985d1fbfb5863de7d92`, authenticated by root source review `8ade21c4ce0a0ca1e388a380dfdfb094e5630a64fcfe6acd125deddac2117157`.

`build-source.py` changes fifteen module assignments: twelve successor source/output paths, the two MAT7 source/review hashes, and the approved metadata count cap from 8192 to 16384. The only function-byte change is the existing preflight error label `finite8192 input map` to `finite16384 input map`. The other 31 definitions are byte-identical; normalized module AST is unchanged. Capsule inputs remain capped at `MAX_FILES-2`, preserving two slots for capsule and independent report. The 256 MiB leaf cap, 2 GiB total cap, full two physical passes, ancestor and final identity checks, chronology, terminal attestations, history equality, late issuance, one-shot exclusive gate output, compiler policy and shared lock remain unchanged.

Pending mandatory descriptors are final MAT7 `materialize_boundary.py`, its root source review V7 (which binds its independent source review), and the V12 guard command template. All three hashes are explicitly null in `source-parameters.template.json`. The generator authenticates MAT7's final V12 source bindings and source reviews before emitting source. The guard template is copied exactly and must dispatch only the unused bindings-V7 gate. The writer's exact-buffer loader keeps its source SHA in both handoff positions; only the future root-request SHA is null.

Preparation acceptance is governed by the immutable contract V9 `c1ee8589d378819348a9ef8636e57e041a3674981dcb237ee54c0b80541fb231`. It retains the exact 24-field acceptance schema `_v2`, so the writer's attestation function is unchanged. Its future accepted result is at `boundary-preparation-root-actual-acceptance-v7.json`, bound to bindings-V7 and capture root-launch-V9.

The fresh writer attempt, root request and root launch use generation V7. The boundary capsule, report, actual acceptance and collection use V7; the physical driver source uses V5. Driver source and review hashes are deliberately pending context, not writer-generation prerequisites: later driver source clearance incorporates the completed writer map. This avoids a source-review dependency cycle. Actual capsule/report/acceptance hashes remain runtime request descriptors, never invented static generation anchors.

This scaffold creates no final `materialize.py`, no finalized templates, no actual requests or runtime outputs, and no final source freeze. Owned tests may render fictional source only in memory and exercise pure interfaces with explicitly fictional leaf inspection. They must not call physical readers, `main`, MAT `prepare`/`materialize`, process scans or proof tools.

`execution_authorization=false`, `compiler_launch_authorized=false`, `proof_acceptance=false`, `full_port_complete=false`.
