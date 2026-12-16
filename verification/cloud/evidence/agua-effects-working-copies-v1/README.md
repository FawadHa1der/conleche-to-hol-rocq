# Working copies from a refused audit

The [first request](../agua-effects-audit-v1/README.md) stopped at
admission. Its six receipts show five completed preflight jobs and
no kernel execution. All 7,032 submitted objects are working copies.
The [completed retry](../agua-effects-audit-v2/README.md) acquired
the same bytes from the two original compiler builds.

The [storage utility](../../rocq_refused_copies.py) compares both
committed archives, both live evidence trees, the object digests,
the retry copies and the live compiler parent bytes. It checks
the failure and success receipts independently. The [index](index.json)
records 375,396,489 bytes and the file modes and modification times.
The [tests](tests.log) cover interruption, link substitution, changed
objects and concurrent creation on disposable fixtures.

Only run on idle trees with both original compiler parents and the
successful retry available. Restore before using the first request
as a direct origin or rechecking it against all of its live inputs.

```sh
python3 -B verification/cloud/rocq_refused_copies.py restore --sha256 212cd5ccbe73d6ec43abbf8f53dc1cc25f4457496edb6bd07a466a3cbffa415c --apply
```

The audit status is unchanged. `full_port_complete=false`.
