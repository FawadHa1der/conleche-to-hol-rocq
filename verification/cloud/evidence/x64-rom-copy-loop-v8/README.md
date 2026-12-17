# Project memory across the register update

Split the memory, table, fuel and frame facts into independent
lemmas. Use them at the [post-store step](../x64-rom-copy-loop-v7/README.md)
without evaluating the whole machine.

The [plan](retry-plan.json) rehashes all 1,571 sources and reparses
1 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler result

The [driver](verify-driver.log) exited successfully. The [origin
review](check-origins.log) verified all 1,571 compiler results across
20,528 files. There were 1,569 matching reuses and 2 new
compiles. No modules failed or were blocked. The [archive](verify.json)
matched all 3,199 files. The new objects are [saved separately](new-compiler-outputs.tar.gz.sha256).

X64DriverRomCommit.mapped_commit now reaches tick 237 from
the matching miss at rom_name +791 (b + 2437266). The heap
cursor update, local spill and preparation of the argument registers
use the existing reader, loaded-text and separation hypotheses.
The subsequent fuel check and call are outside this result.
These additions await recursive kernel checking. `full_port_complete=false`.
