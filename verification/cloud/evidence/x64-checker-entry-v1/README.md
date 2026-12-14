# ca_start to ca_enter on the mode-3 success path

[checker_driver_to_enter](../../../../rocq/X64CheckerEntry.v) composes 24
driver, mode and setup-guard steps with 10,901 descriptor instructions and
three tail instructions. The two decoders use the same scalar state and
current memory at the transition. This covers 10,928 steps and ends at the
PC of ca_enter **before** executing the checker body. It establishes
ModeSetupEntered, physical descriptors, the generated table's ROM bytes and
a readable mode word of 3. No matching Host segment or successful intermediate
execution is assumed.

Inputs include a physical AbiCall, minimum size and signed length bounds,
GuardFits, the loaded entry, mode, guard, descriptor and tail images, and
CodePlacement disjointness from the caller region and stack return slot.
The table, allocation and global offset facts are proved in
[X64CheckerSetup](../../../../rocq/X64CheckerSetup.v).
The [descriptor byte comparison and generator](../x64-checker-stores-v2/README.md)
cover the 5,361 groups and the transfer over ca_abi_decline. The tail literal
has SHA-256 `1f09cb4e54ab4926648f4f51db389392ab24031618d01c9fe395ab0a590fb934`.
The result PC is `W (b + 1763474)` at load bias b. GuardFits bounds b+1763459.
Using the target as an unwrapped address additionally requires
`b + 1763474 < 2^64`. The loader, hardware correspondence, declined cases
beyond the proved branches and checker body remain open.

The runner compiled three new modules and authenticated 239 earlier
compiles. The recursive check of 242 modules and 2,868 project imports
took 137.26 seconds. All four assumption categories were empty. Receipt
SHA-256 `73dc189d06d79bce21bba30c9806666e9b515332ed80e3190e3ca50b8f65ba62`.
The diagnostics archive includes the time-limited implicit record, failed
imports and syntax error, followed by successful trials. It omits copied
.vo files. No diagnostic object was used in the official run.
