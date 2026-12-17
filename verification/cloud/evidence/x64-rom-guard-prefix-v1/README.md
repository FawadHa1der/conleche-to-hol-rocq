# Match the first 24 instructions from ca_start

The [source comparison](comparison.json) retains the 1,801 modules of
[the mapped comparison](../x64-rom-check-agreement-v2/README.md) and
adds seven proof modules and [38 assumption queries](queries.json).
The two planners agree on 1,809 modules, 27,385 imports and 23 targets.

The draft compares entire instruction effects at the visited states
and factors the same numeric execution at the start of descriptor
stores. It keeps the possibility of an earlier terminal when the caller
supplies an address inside the checker text. It retains the remaining
stream in the continuing case. The comparison beyond the guard still
has an independent stream. The descriptor stores, tail and later
segments remain to be aligned.

Source checks give no compiler or kernel credit.
`proof_acceptance=false` and `full_port_complete=false`.

## Compiler result

The [driver](verify-driver.log) exited successfully. The [origin
review](check-origins.log) verified all 1,809 compiler results across
24,922 files. There were 1,801 matching reuses and 8 new
compiles. No modules failed or were blocked. The [archive](verify.json)
matched all 3,724 files. The new objects are [saved separately](new-compiler-outputs.tar.gz.sha256).

The [six closed reports](coverage.json) cover 663 distinct names
in 122 files. The [latest report](closed-X64AlignedHeadAssumptions.json)
covers 38 of these. The mapped_head theorem derives both 24-step
runs to storesStart with the same residual stream and proves the
three StoreInputs facts. A bounded ABI run either ends earlier at a
visited checker address or splits there with the actual remaining
numeric execution. Alignment beyond the guard remains open.

These additions await recursive kernel checking. `full_port_complete=false`.
