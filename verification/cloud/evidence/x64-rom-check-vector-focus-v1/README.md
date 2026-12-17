# Separate the memory equality from the saved slots

The [previous conversion](../x64-rom-check-return-v3/README.md) reached the 300-second
limit after applying `write_memory`. The [new proof](X64RomReturnVector.v)
first checks the effect of changing scratch registers and flags on an
arbitrary state. It instantiates the equality at `savedBoth d` once,
after that small proof closes. This avoids reducing the nested stores
during conversion. All statements and definitions remain unchanged.

The [driver](verified.log) verified 1,768 compiler objects and 23,945
origin files. The module compiled in 3.66 seconds. The [trial](build.tar.zst)
contributes no reusable object or kernel credit.

`proof_acceptance=false`, `full_port_complete=false`.
