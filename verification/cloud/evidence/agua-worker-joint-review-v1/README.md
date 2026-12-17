# Joint worker audit preparation

The [reviewer](../../rocq_joint_review.py) derives the ordered
source union and the exact compiler origin for each module. The
[tests](tests.log) reproduce the previous 7,186-library selection
from five independently recorded source plans and compare the eight
predicted kernel controls with a synthetic driver. They also reject
substitutions of compiler assignments with unchanged counts.

The current [source projection](projection.json) has 122 targets,
7,267 modules and 100,223 imports. It includes ten new worker
modules and both the numeric vector and general traversal targets.
This is a selection only. The latest drafts have no compiler receipts.

```sh
py=/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12
review=verification/cloud/rocq_joint_review.py
"$py" -B "$review" --preview agua-worker-nstr-entry-v5 x64-rom-eq-return-v3 agua-worker-list-high-v1 x64-rom-names-loop-v1
(cd verification/cloud && "$py" -B -m unittest -v test_rocq_joint_review)
```

Use the final successful compiler selections in place of the drafts
before pinning an audit. Keep the worker-call audit first. Compare
`--delta` against both source planners and register the exact ordered
targets and closure hash in the incremental driver. Use `--pin` with
the build name, profile and ordered extra origins to prepare the
review specification. Verify the specification and commit its digest
in the test roster. Recheck it with `--origins` before launch and
`--start` after admission. Only `--finish` checks the completed
kernel receipt. The previous audit is a compiler origin, and the
kernel still checks the entire new selection.

`proof_acceptance=false`, `full_port_complete=false`.
