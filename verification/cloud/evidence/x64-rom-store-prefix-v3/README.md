# Compute signed thresholds separately from the operand

Use [v2](../x64-rom-store-prefix-v2/README.md) as origin. Prove the
closed 32-bit and 64-bit powers and half-widths independently. Rewrite
the unsigned read before comparing the two signed results. Use a short
compiler trial to localize any remaining expensive conversion.
The [full comparison](comparison.json) checks the same 14 public
statements, 39 queries and 25 targets against v1.

The [plan](retry-plan.json) rehashes all 1,817 sources and reparses
1 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,809 verified reuses, 7 new successes,
1 direct failures and 0 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,738 files and the [origin check](check-origins.log) verified
1,816 successful compiles across 25,075 files.

All seven new proof files compiled, including mapped_enter. The only
failure is the 45-second wall limit on X64AlignedStoreAssumptions.
The [new objects](new-compiler-outputs.tar.gz.sha256) match their
receipts. Reuse these with the ordinary report limit and keep the
same sources and queries. There is no closed report yet.

No new kernel credit is claimed. `full_port_complete=false`.
