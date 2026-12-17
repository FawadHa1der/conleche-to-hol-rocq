# One additional worker assumption report

The [publication selection](../agua-worker-list-publications-v1/README.md)
adds 21 proof modules beyond the [pi leaves](../agua-worker-pi-leaves-v1/README.md).
The [new report](../../../../rocq/AguaLListPublicationAssumptions.v)
collects the 53 names from those files and 24 from the twelve eligible
pi modules into a single command. All 77 [fully qualified names](queries.json)
retain their original dependency order and spelling. Only one trailing
Print Assumptions command moves from each file. The [earlier report](../agua-worker-list-report-v1/README.md)
and both queries in AguaLArenaStoreReflag remain unchanged.

The [source baseline](../agua-worker-pi-base-v1/README.md) separates the
33 eligible modules from the older selection and the two-query exception.
The compiler origin is [list stores v2](../agua-worker-list-stores-v2/README.md).
The proposed plan keeps all 14 previous roots, then appends the new
report as root 15. This gives 6,138 source modules and 82,040 direct
imports. The 6,064 matching compiler candidates still require origin
verification. The 74 additions include both reports.

From the repository root, verify the exact names, report bytes and
proof prefixes against the original source commit. The final command
also compares both planners and needs the generated source directories.

```sh
set -euo pipefail
e=verification/cloud/evidence
d="$e/agua-worker-publications-report-v1"
python3 -B verification/cloud/rocq_group_report.py agua-worker-list-publications-v1 agua-worker-pi-base-v1 e0292b3b290102870f5617c2506b4f060d754c89 AguaLListPublicationAssumptions | cmp - "$d/queries.json"
python3 -B "$d/compare.py"
python3 -B "$d/compare.py" --planners
```

After compilation and origin review run `rocq_group_report.checked_report`
for the original and new report using each saved queries.json in its
original order. Both command logs must show closed contexts. Retain
both reports and all earlier targets for recursive checking. These
source checks grant zero compiler or kernel credit.

`proof_acceptance=false` and `full_port_complete=false`.

The [comparison](comparison.json) passed against the unmodified
report verifier and both source planners. The incremental traversal
took 0.63 seconds and the full traversal 8.23 seconds in this run.
