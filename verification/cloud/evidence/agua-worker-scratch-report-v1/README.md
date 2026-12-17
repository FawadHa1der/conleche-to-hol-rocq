# Worker scratch assumption report

This replaces the 44 final queries in the [scratch selection](../agua-worker-pi-scratch-v1/README.md)
with one additional target. All [81 qualified names](queries.json) are
checked against the original sources at `feb116010c32e9f2983e5ffcb5cfca955a6ca8c8`.
Each file keeps its proof prefix and all its imports. Nine dependencies
keep their full bytes and commands, including the separate query in
AguaLPendingBlockPairing. All 20 earlier targets remain selected.

Reproduce the [comparison](comparison.json) from the checkout root with
the generated inputs available.

    python3 -B verification/cloud/test_rocq_group_report.py -v
    python3 -B verification/cloud/evidence/agua-worker-scratch-report-v1/compare.py

Both planners matched on 6,192 source digests and 83,220 direct imports.
The incremental planner took 0.55 seconds and the full traversal took
8.63 seconds. These times measure planning only. The 6,064 candidate
reuses require receipt verification. There are 128 further modules to
compile, including all three grouped reports. Check their respective
[107](../agua-worker-list-report-v1/queries.json),
[77](../agua-worker-publications-report-v1/queries.json) and
[81](queries.json) names against the original logs and require a
closed context for each. Keep all targets for recursive kernel review.

No compiler or kernel credit. `proof_acceptance=false`, `full_port_complete=false`.
