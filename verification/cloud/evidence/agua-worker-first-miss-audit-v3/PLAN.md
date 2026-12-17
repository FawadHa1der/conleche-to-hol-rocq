# Retry the 195-target audit with the same proof controls

The [first](../agua-worker-first-miss-audit-v1/README.md) and
[second](../agua-worker-first-miss-audit-v2/README.md) runs stopped
at the memory reserve. The [checkout comparison](../git-binary-diff-v1/README.md)
measured lower process RSS for a separate Git workload. Its full
byte output matched. The cost of file cache remains uncertain.
The [duplicate recovery](../agua-worker-first-miss-stopped-copies-v1/README.md)
preserves both histories and all four compiler origins.

The [source comparison](comparison.json) matches the union of the
[compiler assignments](origin-plans.log). The [relocation
check](relocation.log) requires the previous delta byte for byte,
predicts the identity digest after relocating five helper paths and
compares all remaining specification fields. The [tests](tests.log)
passed 87 cases. Use the pinned Python with
`-B verification/cloud/rocq_joint_review.py`, one of `--origins`,
`--start` or `--finish` and the following arguments.

```
agua-worker-first-miss-audit-v3 1caf996fa467726b1babea12eeb417b952a14425470bd597c3557b4e8e438403
```

The [specification](origins.json) retains 195 targets, 7,721 project
modules, 112,020 imports and 15,450 inputs. The 21,600 second time
limit, 14 GiB group RSS cap and 7 GiB reserve apply as before.
The independent Lean4Lean experiment is outside this selection.
Only the final phase can verify a successful terminal result.
`proof_acceptance=false`, `full_port_complete=false`.
