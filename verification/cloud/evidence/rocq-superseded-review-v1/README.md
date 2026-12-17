# Recovering identical objects in six closed Rocq diagnostics

These two independent batches cover historical compiler failures. They
preserve all staged sources, controls, receipts, logs, compiler outputs
and every direct input and output of every command, including failed
commands. The only eligible files are successful reuse copies matching
the exact source and object inputs of the 7,117-module worker-reader
kernel audit. Keep that full audit and the original compiler lineage live.
No kernel directories, active compiler origins, or earlier storage batches
are selected. No proof or correspondence credit is granted.

| Batch | Directory | Trials | Recorded reuses before exclusions |
|---|---|---|---:|
| source | rocq-superseded-copies-v4 | agua-source-pending-v2/v3 and x64-main-call-v1 | 2,264 |
| interrupted | rocq-superseded-copies-v5 | agua-pending-verdict-v6/v7/v8 | 5,956 |

Both groups require the original full tar archives, closed nonzero driver
exits tied to the recorded launch, matching origin checks and the pinned
dependency order. The interrupted batch additionally requires the exact
three operator stops published in the verdict trials and pinned by
`restore_rocq_origins.py`. The final compiler must match the same request,
elapsed time, PID, parent, process group, start ticks, log hash and last
line, with a SIGTERM exit and no output or successful marker. The default
archive validator still rejects these stops. The specialized storage path
preserves the original failure and leaves it uncredited.

## Procedure

Work at the repository root. Keep proof tasks and other storage tools,
origin checks and historical readers idle. Confirm no candidate is a new
direct origin. The tool also takes both proof and recovery locks. Use one
batch at a time. Set the variables for the desired batch.

```sh
tool=verification/cloud/rocq_superseded_copies.py
batch=source
d=verification/cloud/evidence/rocq-superseded-copies-v4
```

For the other batch, change both variables together.

```sh
batch=interrupted
d=verification/cloud/evidence/rocq-superseded-copies-v5
```

Create a fresh index once. Stop on any failure. Inspect the selected names,
source and object hashes, counts and byte totals against the reviewed pins.
Commit the exact index and record its independently reviewed SHA-256
before retirement. Preserve the digest with this review.

```sh
( set -C && python3 -B "$tool" plan --batch "$batch" > "$d/index.json" )
sha256sum "$d/index.json"
```

Use the matching reviewed digest for the dry run, application and second
dry run. The second dry run should report zero changes.

```sh
p='<reviewed SHA-256 of this batch’s committed index>'
python3 -B "$tool" retire --batch "$batch" --sha256 "$p"
python3 -B "$tool" retire --batch "$batch" --sha256 "$p" --apply
python3 -B "$tool" retire --batch "$batch" --sha256 "$p"
```

## Restoration

Restore before using a historical directory as a direct origin or checking
its entire lineage. Also use this procedure after an interrupted storage
operation. Keep the live recovery audit, surviving trial files, original
archives, published records, index and digest. Recovery is independent
of every other cache and working directory. Use the same batch and exact
index hash. Append `--only BUILD` to all three commands to recover one
trial. Reserve enough space and inodes for missing objects.

```sh
python3 -B "$tool" restore --batch "$batch" --sha256 "$p"
python3 -B "$tool" restore --batch "$batch" --sha256 "$p" --apply
python3 -B "$tool" restore --batch "$batch" --sha256 "$p"
```

Restoration writes independent regular files without replacing existing
paths. It preserves original bytes, modes, size and mtime in nanoseconds,
and restores the trial directory mtime. Inode identity and access and
change times are outside the archive contract. Do not regenerate an index
from a sparse trial or bypass a changed digest.

`proof_acceptance=false`, `full_port_complete=false`.

## Fixture check

All [121 regression tests](tests.log) passed. Run them from verification/cloud
before any live plan or action.

```sh
python3 -B -m unittest -v test_rocq_extra_copies test_rocq_superseded_copies test_rocq_diagnostic_archive test_rocq_startup_copies test_rocq_staged_sources test_rocq_worker_guard_copies test_rocq_cold_cache test_rocq_refused_copies
```

Fixture checks do not establish eligibility in the current workspace.
Keep live data unchanged until the corresponding plan, review and
retirement dry run pass.
