# Check the frontend branch after both calls

The [byte comparison](decision_bytes.py) matches [47 bytes](bytes.json)
including five relative transfers in the pinned checker. The driver
[continues from the restored slots](../../../../rocq/X64DriverFrontReturned.v)
and [models the decision](../../../../rocq/X64FrontDecision.v)
in seven, five or six further instructions according to the branch.
On rejection, the source observation retains the word-size bound and
ROM prefix match. On success the next call is prepare_prelude.
This selection includes [the slot recovery](../x64-rom-front-slots-v1/README.md).

The [targeted and full planners](compare.py) produce byte-identical
[plans](comparison.json) with 1,769 sources and 26,496 imports.
All 1,702 candidate compiler imports match their original source rows.
The 67 new compiler inputs include the earlier pending selections.
The [grouped report](queries.json) covers all 57 public theorems in
these additional proof files.

These are source checks. Compilation, closed assumption reports
and recursive kernel checking are pending. Retain all 18 roots.
`proof_acceptance=false`, `full_port_complete=false`.
