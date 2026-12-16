# An early claim followed by failure of Main's first report

[EarlyClaim](../../../../rocq/SourceParallelWorkerEarlyClaim.v)
schedules the first worker after spawning its task and before
creating the remaining tasks. It obtains the idle lock, ticket
and key zero. The prefix supports either marking flag.

[EarlyFault](../../../../rocq/SourceParallelWorkerEarlyFault.v)
selects a failed first report, registration and exceptional stop.
Main resolves every promise. The [installer](../../../../rocq/SourceParallelWorkerCleanupInstaller.v)
computes the check and publishes its own result after that cleanup.
Its resolver loses to the stored result. The worker keeps no key.

[EarlyDrain](../../../../rocq/SourceParallelWorkerEarlyDrain.v)
combines this schedule with the stored waits. In `early_fault`
the number of parts must be positive and reverse row zero must be
empty. The `zero_gate` corollary derives both for the actual chunk
count, a nonempty declaration list, a positive job count and a
positive report stride. This is one mark-free execution with one
interrupted installer. Multiple interrupted installations, retained
keys, marking, general progress and native task identity remain open.

The [combined plan](delta.json) preserves all 1,789 module entries
in the [alias rewrite](../main-stop-install-drain-v2/README.md).
It adds four files and one root. The 42 roots cover 1,793 modules
and 21,546 imports. The new root alone has 1,772 modules and 20,934
imports. All 25 new proof scripts have closing commands, with four
assumption queries. There are no new module aliases.

Reconstruct the plan here with

```sh
python3 -B ../../rocq_plan_delta.py unpack ../main-stop-selected-v2/plan.json inputs delta.json
```

Use this combined selection for the next compile so the independent
predecessor of the new installer can be checked in the same run.
Use the two origins listed in the alias rewrite. Compilation and
recursive checking remain pending. `full_port_complete=false`.
