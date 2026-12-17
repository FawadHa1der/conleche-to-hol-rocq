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
