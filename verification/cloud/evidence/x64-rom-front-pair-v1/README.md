# Two frontend calls after the reserved-pins return

The [byte check](front_bytes.py) compares the pinned ELF, linked
checker, generated instruction widths, assembly and staged program.
All [60 bytes](bytes.json) across three call sites match. The first
two are consecutive. The third follows a separate branch and
prepare_prelude. Its byte check gives no execution credit.

The [driver draft](../../../../rocq/X64DriverFrontPair.v) follows
successful reserved-pins publication to builtin_prelude and front_run.
It retains the guard rejection and threads the same choice stream.
The [source draft](../../../../rocq/AguaLCheckLoadedFront.v) projects
the branch that tests the frontend result. The successful return
now carries an R14 bound derived from the incoming Ready record
and register preservation. This adds no input premise.

The [comparison](compare.py) reverses the two new lines of that
strengthening to recover the prior source, verifies the revised tail
against the [compiler origin](../x64-rom-pair-report-v8/README.md)
and checks all earlier targets. The [plans](comparison.json) match
on 1,749 sources with 25,846 imports. The 47 new compiler inputs
include a [report](queries.json) covering 46 public statements from
the six new proof files. Retain all 14 targets for recursive review.

No new proofs have been compiled for this selection.
`proof_acceptance=false`, `full_port_complete=false`.
