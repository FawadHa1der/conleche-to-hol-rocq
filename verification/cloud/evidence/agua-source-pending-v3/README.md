# Retry the record fields and pending destination test

This [selection](plan.json) has the same 1,040 modules and 10,459
imports as the [first run](../agua-source-pending-v2/README.md).
The changes specialize the five field positions before rewriting
the decoder and explicitly unfold the array predicate before the
Boolean test. The previous 1,029 compiler records can be considered
for reuse. All copies still require exact source and dependency hashes.
`full_port_complete=false`.

## Linux result

The [diagnostic](diagnostics.json) and [origin check](check-origins.log)
cover 1,031 successes. The pending program and marker compiled after
unfolding the predicate. The field rewrite in AguaLEnvRecCi still
failed, blocking eight dependents. The [archive](build.tar.gz) and
[two new objects](new-compiler-outputs.tar.gz) have SHA-256 sidecars.
The [retry](../agua-source-pending-v4/README.md) uses transitivity of
word and option equalities.
