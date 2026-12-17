# Generalize the release over any machine state

Use the exact source from the [successful diagnostic](../x64-rom-tail-focus-v1/README.md). Factor the register lemma over symbolic data to avoid converting through the whole computed flags and decrement. Instantiate under the final R14 projection. The trace and all premises remain unchanged.

The [plan](retry-plan.json) rehashes all 1,702 sources and reparses
1 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler result

The [driver](verify-driver.log) exited successfully. The [origin
review](check-origins.log) verified all 1,702 compiler results across
22,855 files. There were 1,691 matching reuses and 11 new
compiles. No modules failed or were blocked. The [archive](verify.json)
matched all 3,534 files. The new objects are [saved separately](new-compiler-outputs.tar.gz.sha256).

The [paired traversal](closed-X64RomPairAssumptions.json) and
[initial reader](closed-X64InitialReaderAssumptions.json) reports
both printed a closed context for all 99 named queries. The checking
commands spent 43.005 and 40.855 seconds on the queries. The vector
tail includes both seven-step exhaustion and the nine-step jump.
Successful continuation still depends on the modeled call results.
Keep the second traversal, stopped outcomes and both reports in the
next selection. This diagnostic does not establish full x64 execution.

These additions await recursive kernel checking. `full_port_complete=false`.
