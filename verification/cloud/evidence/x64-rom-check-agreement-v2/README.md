# Select the explicit contradiction in the fuel proof

The first build spent its 300 s budget on discrimination. Select the equality Run explicitly in source_exhausted. All statements and source obligations stay unchanged.

The [plan](retry-plan.json) rehashes all 1,801 sources and reparses
1 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler result

The [driver](verify-driver.log) exited successfully. The [origin
review](check-origins.log) verified all 1,801 compiler results across
24,798 files. There were 1,797 matching reuses and 4 new
compiles. No modules failed or were blocked. The [archive](verify.json)
matched all 3,675 files. The new objects are [saved separately](new-compiler-outputs.tar.gz.sha256).

The [five closed reports](coverage.json) cover 625 distinct names in
115 files. The [combined check](recheck-merged.json) matches all 32 new
queries to the command log of the [checked receipt](closed-X64CheckAAgreementAssumptions.json).

X64DriverCheckAComparison.mapped_comparison assumes ReaderInputs, the
high address bound, mapped checkerText and separation. It derives the
initial source, the bounded ABI call and a comparison at the end of
the check_a path via the anonymous miss. The fuel proof connects the
active first phase to the source with the original fuel. The comparison
retains resource exits, source errors and the phase B branch on the
actual phase A heap. It quantifies over separate choice streams. The
agreement does not identify the path as part of the same ABI trace.

These additions await recursive kernel checking. `full_port_complete=false`.
