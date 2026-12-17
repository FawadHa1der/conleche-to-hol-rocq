# Keep the RAX constructor visible in both sibling calls

Name the local register equality ResultEq when proving the successful
fold and compact outcomes. The [earlier run](../x64-rom-check-return-v5/README.md)
stopped when the fold proof supplied a proposition for the register.
Keep the theorem statements, proof targets and both reports.

The [plan](retry-plan.json) rehashes all 1,787 sources and reparses
2 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler result

The [driver](verify-driver.log) exited successfully. The [origin
review](check-origins.log) verified all 1,787 compiler results across
24,452 files. There were 1,780 matching reuses and 7 new
compiles. No modules failed or were blocked. The [archive](verify.json)
matched all 3,671 files. The new objects are [saved separately](new-compiler-outputs.tar.gz.sha256).

The [coverage check](coverage.json) matched 593 distinct qualified
names in 107 files. Each result below joins the query manifest,
original compiler receipt, object digest and closed-context log.

| Report | Names | Files | Print Assumptions time |
| --- | ---: | ---: | ---: |
| [Initial reader](closed-X64InitialReaderAssumptions.json) | 44 | 6 | 40.855 s |
| [Pair](closed-X64RomPairAssumptions.json) | 55 | 18 | 43.005 s |
| [Frontend](closed-X64FrontAuditAssumptions.json) | 448 | 74 | 43.953 s |
| [Return](closed-X64CheckAReturnAssumptions.json) | 46 | 9 | 40.492 s |

The [independent frontend comparison](recheck-merged.json) also matched
all eight uncompiled report sources and the exact Print Assumptions
character range in the [timed log](merged.log). The two previously
compiled reports retain their original receipts. The new reports
were compiled in this build.

[reader_return](../../../../rocq/X64DriverCheckAComplete.v) requires
ReaderInputs, Setup and the reserved-return trace on the same stream.
It distinguishes normal return, error, abort and exhaustion.
The [original selection](../x64-rom-check-return-v1/README.md) includes the
comparison against the pinned executable. No unconditional machine
or ABI result follows from these premises.

These additions await recursive kernel checking. `full_port_complete=false`.
