# Reach the first actual string interning call

Continue the [cursor update](../x64-rom-copy-loop-v8/README.md)
through the fuel check, conditional branch and near call. The
[byte comparison](comparison.log) covers 527 consecutive bytes
and checks both relative destinations against the pinned PIE.
The target ends at callee entry.

The [plan](retry-plan.json) rehashes all 1,574 sources and reparses
3 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler result

The [driver](verify-driver.log) exited successfully. The [origin
review](check-origins.log) verified all 1,574 compiler results across
20,609 files. There were 1,571 matching reuses and 3 new
compiles. No modules failed or were blocked. The [archive](verify.json)
matched all 3,214 files. The new objects are [saved separately](new-compiler-outputs.tar.gz.sha256).

X64DriverRomStringCall.mapped_string_call reaches the entry of
ca_f_intern_nstr at b + 2123443 on the matching path. The trace
records 240 numeric ticks from the miss and a return address of
b + 2437281 on the stack. ReaderInputs, base bounds, loaded checker
text and separation are still required. Execution of the callee
remains open.
These additions await recursive kernel checking. `full_port_complete=false`.
