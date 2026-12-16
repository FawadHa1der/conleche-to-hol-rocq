# Reduce worker compile memory after the 12 GiB stop

The [previous build](../main-stop-install-drain-v1/README.md)
stopped while creating module aliases in RegisteredHistory. The
preceding import took 76.095 seconds. ControlProjection alone had
a 39,992,511-byte object. Rocq materializes the aliases in its
environment and exports them in the containing module.

The pending sources now reference the original modules directly.
The [comparison](compare.py) replays the changes from the previous
source archive. It checks the exact hashes of the 20 results after
deleting 274 alias declarations and expanding the heads of 1,670
qualified names. All 21,402 imports and 1,789 module names are
unchanged. No successful compiler output was invalidated. The
41 targets are the same, with the last two moved to the front to
let coqdep visit independent workers before RegisteredHistory.
The actual coqdep reports still determine order and dependencies.

Repeat the comparison and prepare the [plan](delta.json) here with

```sh
python3 -B compare.py
python3 -B ../../rocq_plan_delta.py unpack ../main-stop-selected-v2/plan.json inputs delta.json
```

Use the incremental main profile with compile-only and keep-going.
Give it both main-stop-install-drain-v1 and main-stop-race-v2 as
origins. Their 1,762 distinct success markers leave 27 new compiles
if all pass the driver checks. Compile time, memory use, recursive
checking and the remaining correspondence are open.
`full_port_complete=false`.
