# Compile the output path independently of the checker

The [selector](../../rocq_diagnostic_slice.py) walks the complete
dependency graph in topological order. It propagates changes in
source or dependencies and separately propagates the deferred
checker dependency. It reduces the independent part to five targets
and includes their entire closure. The linked build retains all
nine full targets.

| Selection | Modules | Imports | Extensions beyond the verdict audit |
| --- | ---: | ---: | ---: |
| Full | 2,060 | 25,031 | 47 |
| Diagnostic | 461 | 5,916 | 32 |

Reproduce the selection from the repository root at the source
revision of this plan. The command creates a fresh output file.
Keep the generated sources in their original locations.

```sh
d=$(mktemp -d)
python3 -B verification/cloud/rocq_diagnostic_slice.py verification/cloud/evidence/agua-pending-verdict-v10/plan.json verification/cloud/evidence/agua-elf-print-request-v1/plan.json "$d/selection.json" \
  --defer AguaLNumericChecker \
  --extra-root "$PWD"/verification/cloud/evidence/name-promotion-control-f7-independent-source-v2/generated-source-snapshots \
  --extra-root /workspace/.proof-native/linux-generated \
  --extra-root /workspace/.proof-native/checker-byte-groups-v1 \
  --extra-root /workspace/.proof-native/checker-link-segments-v3 \
  --target AguaLELFRequestImage \
  --target AguaLInstallationCount \
  --target AguaLPendingDecodedCalls \
  --target AguaLPendingAppendCall \
  --target AguaLPendingLoaded \
  --target AguaLEnvInstallValue \
  --target AguaLPendingPromoted \
  --target AguaLELFRequestAssumptions \
  --target AguaLELFMainReturn
cmp "$d/selection.json" verification/cloud/evidence/agua-elf-output-local-v1/delta.json
python3 -B verification/cloud/rocq_plan_delta.py unpack \
  verification/cloud/evidence/agua-elf-print-request-v1/plan.json \
  "$d/inputs" verification/cloud/evidence/agua-elf-output-local-v1/delta.json
cd verification/cloud
python3 -B -m unittest test_rocq_diagnostic_slice test_rocq_plan_delta test_rocq_dependencies test_rocq_incremental
```

The selection reproduced the stored bytes. All 45 tests passed.
Actual compiler reuse still requires matching objects, dependency
hashes and receipts. Proof acceptance and full port completion
remain false.
