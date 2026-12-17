# Source baseline for selecting worker assumption queries

This [delta](delta.json) appends only AguaLArenaStoreReflag to the
[earlier list report](../agua-worker-list-report-v1/README.md) for
source comparison. All its imports already occur in that plan.
Its two separate queries remain intact. No compiler run or additional
recursive root is requested for this baseline.

The [source verifier](../agua-worker-publications-report-v1/compare.py)
checks the exact extension and all 6,104 original entries before
selecting the other 33 drafts. Use list stores v2 as the actual
compiler origin. The recursive target list is derived from the
14 original publication roots plus the new report.

`proof_acceptance=false` and `full_port_complete=false`.
