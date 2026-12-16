# Draining the selected race after the first report failure

The [39-target plan](plan.json) extends [v1](../main-stop-selected-v1/README.md)
with three modules. It retains all 1,781 earlier module records and
selects 1,784 modules and 21,223 direct imports. Use this combined plan
for the compiler run.

[Timing](../../../../rocq/SourceParallelSelectedTiming.v) reattaches
the controlled live calls around the outstanding installer.
[Prefix](../../../../rocq/SourceParallelSelectedPrefix.v) recovers
the ordered task origins, registered closure and bounded reference
read. [Drain](../../../../rocq/SourceParallelSelectedDrain.v) carries
the resumed actor's statistics into the next loop, reads the stop
flag, records both replies and connects the first report failure to
a Main IO suffix that halts with code 3.

The proposed schedule still has one declaration, two workers, positive
parts and marks disabled. It constructs the task table at the resumed
loop. An uninterrupted stored task history across the earlier claim
and cleanup, arbitrary concurrent schedules, native correspondence
and the complete CLI remain open. Only source and import checks have
run. Compilation and recursive checking are pending.
`full_port_complete=false`.
