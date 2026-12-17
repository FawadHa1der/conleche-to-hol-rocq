# Share pending Rocq assumption traversals

The earlier two [successful x64 reports](../x64-rom-pair-report-v8/README.md)
spent 43.005 and 40.855 seconds inside Print Assumptions. Each pending
report imports nearly its whole family's dependency graph. Grouping the
pending commands leaves a single traversal per family.

| Selection | Previous commands | New commands | Files queried | Fully qualified names | Prior import counts summed | Distinct imported modules |
|---|---:|---:|---:|---:|---:|---:|
| [Frontend](../x64-rom-front-audit-v1/README.md) | 8 | 1 | 74 | 448 | 13,917 | 1,774 |
| [Worker](../agua-worker-list-audit-v1/README.md) | 5 | 1 | 137 | 393 | 30,839 | 6,211 |

[The planner](../../rocq_merge_reports.py) only replaces uncompiled
report files consisting of imports and a single assumption query.
It rejects an imported report, duplicate name, overlapping module,
changed proof source or changed target. All origin rows remain, including
the two earlier compiled queries. Every earlier proof target keeps its
relative order. Original selections and report files stay in Git.

Both targeted and full source planning produced identical bytes.
[The independent reviewer](check_merge.py) reproduced the [queries and
plans](review.json) from pinned inputs without using either planner.
The [22 regression tests](tests.log) and [negative controls](independent-tests.log)
passed. Recheck from the checkout root.

```sh
python3 -B verification/cloud/rocq_merge_reports.py x64
python3 -B verification/cloud/rocq_merge_reports.py worker
python3 -I -B verification/cloud/evidence/rocq-merge-reports-v1/check_merge.py
```

Import counts measure repeated dependencies. Actual elapsed time and
peak memory require live measurements. Keep the same limits. For each
successful compile, verify the marker, source, receipt, object digest
and closed output using `rocq_group_report.checked_report`. Also check
the command character range in the timed output with `check_merge.py`.
A timeout or open context needs diagnosis before recursive checking.
All proof targets and the complete import graph still require a fresh
recursive check with all four assumption categories empty.

`proof_acceptance=false`, `full_port_complete=false`.
