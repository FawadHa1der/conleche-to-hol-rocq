# Separate recovery store for the later worker retries

The [worker batch](../../rocq_cold_cache.py) binds the three indexes
for [worker v3](../agua-worker-copies-v3/README.md),
[v4](../agua-worker-copies-v4/README.md) and
[v5](../agua-worker-copies-v5/README.md). The [initial batch](../rocq-cold-cache-v1/README.md)
retains its own plan, stores and commands. The worker operation only
compares compressed recovery files and their expanded hashes. It never
edits a proof directory. The [38 tests](tests.log) cover separate
store rosters, damaged payloads, interrupted operations, lock conflicts
and restoration.

When proof directories are idle, save the output of
`python3 -B verification/cloud/rocq_cold_cache.py plan --batch worker`
in plan.json here. Review and commit the plan before using its SHA-256.
Keep the same batch argument on every operation. No live change was
made by the tests.

`proof_acceptance=false`, `full_port_complete=false`.

## Live inventory

The [worker plan](plan.json) has SHA-256
`35875e06e3790f9ce3b64c205b917832fa7d1c1d8d9cd5e471d217a8597ecaab`.
The three pinned stores hold 4,064 distinct objects plus 7,893
duplicate compressed copies totaling 334,409,463 bytes. The check
requires equal compressed bytes and verifies every expanded digest.
