# Supply each preserved register separately at the stored state

Keep the saved local writes symbolic until the memory and register
identities have each been checked. Supply all projections explicitly
to the constructor lemma, with no changes to its premises or result.
Retain the short diagnostic and all original report names.

Add the [initial reader](../x64-rom-initial-source-v1/README.md)
to the four existing paired ROM targets. The [two planners](comparison.json)
agree on all 1,702 sources and 24,827 imports. The [comparison](compare.py)
checks that the vector proof is the only changed module in the reader
plan. Keep all earlier targets, both assumption reports and the exact
compiler receipts. The sole compiler origin is paired ROM v4. It has
1,686 verified successes. Validate the [55 previous names](../x64-rom-pair-report-v1/queries.json)
and the [44 additional names](../x64-rom-initial-source-v1/queries.json)
against their actual successful commands after origin review.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,686 verified reuses, 5 new successes,
1 direct failures and 10 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,482 files and the [origin check](check-origins.log) verified
1,691 successful compiles across 22,675 files.

X64RomVectorStore and four initial reader files now compile, including
AguaLInitialReader. X64RomVectorTail hit the 45-second diagnostic
limit at the positive fuel step in entered. Both assumption reports
remain blocked. The kernel audit has not run.
No new kernel credit is claimed. `full_port_complete=false`.
