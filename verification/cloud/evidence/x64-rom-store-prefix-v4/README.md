# Run the unchanged store assumption report with the normal limit

Use [v3](../x64-rom-store-prefix-v3/README.md) as compiler origin.
Only the 45-second diagnostic limit stopped the last attempt. Keep
all sources, the query order and both dependency checks unchanged.
The [full comparison](comparison.json) checks the same 14 public
statements, 39 queries and 25 targets against v1.

The [plan](retry-plan.json) rehashes all 1,817 sources and reparses
0 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.
