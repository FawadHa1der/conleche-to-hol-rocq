# Recover the installed value at each pending position

The [dispatcher](../../../../rocq/AguaLInstallDeferred.v) follows
install_step_go, including reset, physical tag and name loads, early
returns and pin scans. A nonzero pending flag comes from install_value.
Tags 2, 3 and 4 select the definition, theorem and opaque-value EREC
codes 0, 1 and 2. The pin scan is read-only. The result of installation
therefore decodes from the selected group pointer using the header and
value from the same heap as the row loads.

[Promotion](../../../../rocq/AguaLPendingInstalled.v) uses that decode
as the input to promote_vg. It keeps the destination pointer handed to
pend_push and derives EREC extension through promote_new and scratch_drop.
When the promoted handle words fit, the returned group decodes in
the heap immediately after that installation step.

[The fold](../../../../rocq/AguaLPendingInstalledFold.v) derives the
pool size bound from the ABI and transports it backwards through the
calls by array size preservation. Every live pending index has an
installation, a promoted pointer, the rest of the ordered traversal
and a phase B call on successful completion. The handle bounds and
preservation of the promoted record across later steps and compaction
remain open. The dispatch argument uses the literal action lemmas,
leaving the larger frontend and semantic correspondence work separate.

Reconstruct [the selection](delta.json) here with

```sh
python3 -B ../../rocq_plan_delta.py unpack ../agua-elf-print-request-v1/plan.json inputs delta.json
```

The twelve roots cover 2,081 modules and 25,286 imports. The
[previous 2,072 entries](../agua-elf-tail-queue-v1/README.md) are
unchanged. The nine additions include six existing dependencies.
This is a draft. Compilation and recursive checking remain pending.
`full_port_complete=false`.
