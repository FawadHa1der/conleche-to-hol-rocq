# Decode symbolic payloads through list lemmas

The [first build](../x64-rom-store-prefix-v1/README.md) timed out
on the immediate load. Separate the unsigned and signed payload reads
from decoding of the prefix and the ModR/M byte. Add a direct import
of X64DecodeRM. The [source comparison](comparison.json) matches all 14
public statements byte for byte after comment removal, counts nine
new local lemmas, and checks the same 39 queries over seven modules.

The [plan](retry-plan.json) rehashes all 1,817 sources and reparses
1 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,809 verified reuses, 0 new successes,
1 direct failures and 7 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,675 files and the [origin check](check-origins.log) verified
1,809 successful compiles across 25,006 files.

The 300-second limit expired in `X64StoreNumericBytes` after
`unsigned_payload` closed and `signed_payload64` rewrote its width
hypothesis. The next command attempts a conversion between signed
decoders. The seven dependent compiles remain blocked.

No new kernel credit is claimed. `full_port_complete=false`.
