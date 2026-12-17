# Keep register names distinct from the preservation proofs

Rename the two local equality hypotheses in prep_destination. Keep
the [preceding selection](../x64-rom-copy-prep-v2/README.md) and
all statements unchanged.

The [plan](retry-plan.json) rehashes all 1,559 sources and reparses
the changes against the fixed dependency graph. The driver checks both
dependency reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler result

All [1,559 compiler records](check-origins.log) verified across
20,139 files. The driver [exited successfully](verify-driver.log)
with 1,556 verified reuses, three new compiles and no failures
or blocked modules. The [diagnostic archive](verify.json) matched
all 3,184 files. The three new objects are preserved separately
with their [digest](new-compiler-outputs.tar.gz.sha256).

The [numeric suffix](../../../../rocq/X64DriverRomCopyPrep.v)
takes 212 instruction ticks from the first anonymous miss to
rom_name +707, at relocation base +2,437,182. It reaches the
computed copy pointers. The [mapped theorem](../../../../rocq/X64RomMappedPrep.v)
derives installation of the 428 bytes from the entire loaded checker
text, relocation bounds and separation. ReaderInputs remain explicit.
The source calculation reaches words 69 and 113. The corresponding
x64 stores remain to be proved.

The [earlier conversion](../x64-rom-copy-prep-v1/README.md)
hit the 45-second limit. With the continuation generalized,
[the same arena source theorem](../x64-rom-copy-prep-v2/README.md)
compiled in 2.372 seconds. Recursive checking of the additions
is still pending. `full_port_complete=false`.
