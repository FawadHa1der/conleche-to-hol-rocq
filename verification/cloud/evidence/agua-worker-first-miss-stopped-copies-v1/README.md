# Recoverable objects in two stopped audits

The [first](../agua-worker-first-miss-audit-v1/README.md) and
[second](../agua-worker-first-miss-audit-v2/README.md) kernel attempts
remain stopped. The [37 tests](tests-1.log) include both archived
builds. The [committed plan](plan.json) and [initial check](before.json)
cover 7,721 duplicate objects in each. Four compiler origins hold
the original bytes. Both attempts keep their sources, requests,
logs, markers, controls and terminal records.

The [preview](preview.json) and [operation](retired.json) matched
15,442 copies and 1,017,195,448 logical bytes. Free space rose by
1,048,694,784 bytes between [before](immediate-before.log) and
[after](immediate-after.log). The [post-check](checked.json) found
no remaining duplicates or directory repairs. The [recovery
preview](restore-preview.json) matched both inventories.

Keep the original four compiler builds, both stopped build directories,
historical evidence, tool and plan intact. Restore before historical
replay or storage work that changes the six builds. Use the original
workspace and owner with all proof, storage and reader jobs idle. Allow
space and inodes for both inventories. After interruption recover both
together. Restored inodes and ctimes will differ.

```bash
py=/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12
tool=verification/cloud/rocq_first_miss_stopped.py
pin=3457f1c0070486822be4630e23443c2d48c142e50ad11a777dc719f5fb8b4593
"$py" -B "$tool" restore --sha256 "$pin"
"$py" -B "$tool" restore --sha256 "$pin" --apply
"$py" -B "$tool" verify --sha256 "$pin"
```

Confirm 7,721 in each initial count of the last check.
`recursive_kernel_checked=false`, `proof_acceptance=false`,
`full_port_complete=false`.
