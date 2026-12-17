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
