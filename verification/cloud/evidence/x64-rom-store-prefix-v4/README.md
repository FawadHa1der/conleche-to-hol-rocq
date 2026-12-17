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

## Compiler result

The [driver](verify-driver.log) exited successfully. The [origin
review](check-origins.log) verified all 1,817 compiler results across
25,167 files. There were 1,816 matching reuses and 1 new
compiles. No modules failed or were blocked. The [archive](verify.json)
matched all 3,683 files. The new objects are [saved separately](new-compiler-outputs.tar.gz.sha256).

[All seven closed reports](coverage.json) cover 702 distinct names
in 129 files. The final [39-name command](closed-X64AlignedStoreAssumptions.json)
took 45.806 seconds under the ordinary policy. The
[decoder measurement](decoder-timing.json) compares a 300.15-second
timeout in v2 with a successful 1.04-second compile in v3.

X64DriverCheckAEnter.mapped_enter preserves the reader, address, byte
and separation assumptions. For each choice stream, the 24-step guard,
10,901 descriptor instructions and three-instruction tail reach ca_enter
with matching numeric and mapped states. A shorter ABI execution requires
a target inside the mapped text. The comparison from ca_enter to the
later miss still needs alignment.

These additions await recursive kernel checking. `full_port_complete=false`.
