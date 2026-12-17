# Pending list worker assumption report

Use the [grouped query procedure](../x64-rom-pair-report-v1/README.md)
on the uncompiled [division and pi_ls selection](../agua-worker-list-pi-v1/README.md).
All ten original targets remain. The extra target imports the 38 new
modules and names all [107 original queries](queries.json). The only
change to any of the drafts in the pinned commit is relocation of
the final Print Assumptions command.

Reproduce the two [source plan comparisons](comparison.json) and the
original query check from this commit with

```sh
python3 -B verification/cloud/rocq_group_report.py agua-worker-list-pi-v1 agua-worker-list-stores-v2 4e3ff85acc716bbd9bd9704cac39af16a5f7b534 AguaLListWorkerAssumptions | cmp - verification/cloud/evidence/agua-worker-list-report-v1/queries.json
python3 -B verification/cloud/evidence/agua-worker-list-report-v1/compare.py
```

Both planners agree on 6,103 modules and 81,190 imports. The origin
is list-stores v2. A provisional compile must still close the complete
report. Check it with rocq_group_report.checked_report after origin
review. Preserve failed or incomplete attempts. Keep the original
target list in the recursive kernel check along with this report.

`full_port_complete=false`, `proof_acceptance=false`.
