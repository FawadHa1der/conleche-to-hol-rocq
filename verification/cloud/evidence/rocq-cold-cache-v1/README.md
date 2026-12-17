# Sharing verified recovery copies

Nine superseded-retry recovery stores contained 30,729 duplicate
compressed blobs. The [plan](plan.json) identifies every location
from its pinned index, including the retained copy. The utility
verified the decompressed SHA-256 and size, byte equality of duplicates
and file metadata before retirement. The [post-check](post-return.json)
confirmed 7,220 unique objects remain and zero further retirements.
See [tests](tests.log), [dry run](dry-return.json) and [application](apply-return.json).

This affects optional recovery stores only. All original indexes,
proof working directories, Git archives and receipts are unchanged.
Before using `rocq_startup_copies.py` to restore any of these nine
stores, rehydrate its compressed duplicates. Set `STORE` to the exact
directory name in [the plan](plan.json) under `stores`, for example
`startup-copies-v1`. Omit the `--only` argument and its value to
rehydrate all nine. Use an idle proof workspace for changes.

```sh
python3 -B verification/cloud/rocq_cold_cache.py restore \
  --sha256 a701055bf3c6311b4fe1cc6d12d0eaa6300a170ab0de9397239a53a99ffbb265 \
  --only "$STORE" --apply
```

The [before](space-before.log) and [after](space-after.log) readings
measure available filesystem space, including intervening Git writes.
`full_port_complete=false`.
