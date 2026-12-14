# Promotion through the general memo put proof

The [incremental build](build.tar.gz) reused 898 authenticated compiles
and completed 66 more, including the repaired memo write frames, logical
miss, rehash, growth, fresh insertion and general put invocation. It stopped
at module 965 of 1,019, `AguaLArenaNamePromotionMemoCalls`. Rocq rejected
the reserved keyword `at` in the destructuring pattern for the position.
No recursive check ran.

Renaming just that binder and its two substitution references to
`whereFound` let the same proof compile in a [bounded trial](diagnostics.tar.gz).
The diagnostic retains the source, inputs, logs, output hashes and receipt.
It excludes copied objects and gives no kernel credit. The full build and
audit still need a fresh directory. The earlier attempt remains in
[version 9](../agua-checker-reset-guards-v9/README.md).
