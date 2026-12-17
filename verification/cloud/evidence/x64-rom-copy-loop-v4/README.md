# Apply the carry flag theorem at the incremented address

Instantiate the unsigned comparison directly and compose it with
the supplied loop test. The [earlier proof](../x64-rom-copy-loop-v3/README.md)
used a rewrite after reducing the flag projection.

The [plan](retry-plan.json) rehashes all 1,565 sources and reparses
1 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler result

The [driver](verify-driver.log) exited successfully. The [origin
review](check-origins.log) verified all 1,565 compiler results across
20,331 files. There were 1,562 matching reuses and 3 new
compiles. No modules failed or were blocked. The [archive](verify.json)
matched all 3,196 files. The new objects are [saved separately](new-compiler-outputs.tar.gz.sha256).

The [mapped copy](../../../../rocq/X64DriverRomCopy.v) extends
the [212-tick setup](../x64-rom-copy-prep-v3/README.md) to 229 numeric
ticks at rom_name +749, relocation base +2,437,224. It uses the same
ReaderInputs, mapped text and separation hypotheses. The two stores
write the characters E and q into words zero and one. The second
iteration uses the first updated heap. The postcondition gives the
physical readback of 69 and 113 and the memory relation to copiedEq.
See the [separate instruction comparison](../x64-rom-copy-loop-v1/source-comparison.log).

These additions await recursive kernel checking. `full_port_complete=false`.
