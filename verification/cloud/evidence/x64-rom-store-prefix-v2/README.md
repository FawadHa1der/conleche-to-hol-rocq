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
