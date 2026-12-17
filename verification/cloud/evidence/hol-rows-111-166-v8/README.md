# Match fully polymorphic declarations in the HOL replay

The [previous replay](../hol-rows-111-166-v7/README.md) reached the
first of three direct definitions with multiple independent generated
type variables. The [observer](../../hol_knot_multi_types.py) pins the
three quotations and their principal type schemes. For each fresh
parse it validates a disjoint bijection of two, three or two type
variables, respectively. It checks the complete proposition in both
directions and retains the original declaration and registration
checks. The source formulas and proofs are unchanged.

The [separate review](review.py) checks both complete term trees and
matches the 362 earlier theorem records to the archived replay. All
[73 tests](final-tests.log) passed before launch. These tests give no
registration credit.

`full_port_complete=false`.

## Reviewed result through row 166

The [runtime](driver.log) completed all 23 commands. OCaml executed
the initializers in 677.927 seconds, with peak sampled RSS of
460,840,960 bytes. The Cloud client disconnected during the run.
No terminal tool response was recovered. The [Linux monitor](driver-exit.json)
retained the real wait status for the child of the verified launch.
The [driver check](verify-driver.log) confirmed exit zero, no signal
and the completed result hash. The [archive](build.tar.gz.sha256)
was compared with the live build before reconstruction.

The [reconstruction](checked-replay.json) reproduced the audit and
the [independent component review](component-review.json) accepted the
56 mathematical sources. The checked prefix now covers 507 of 1,758
sources, with 610 registered units including support. The reviewer
checked 3,247 command inputs, 320 closed exports, 154 declarations,
three new types and six witnesses. It compared 381 earlier observer
events and 362 earlier theorem records, including the open-site case.
All three fresh type maps were reversible. The three existing axioms
and 34 rewrites are unchanged.

Use result `8e91b39bb52c303eba1396aed8ce5109a92756a958764db0f1b052b6206dea5d`
and review `ace94d03b6b4fd32c3932f9b538289f614dc80abaaa5d2aa64fb4ae89fbe193c`
for the next replay. The full port still has open correspondences.
`proof_acceptance=false`, `full_port_complete=false`.
