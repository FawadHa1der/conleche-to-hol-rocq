# From buffered reads to checker return

The [draft](../../../../rocq/AguaLELFBufferedExecution.v) uses the
actual register state, memory and remaining choices after the serial
CALL. The proof constructs the ABI facts for that state. Both executions
in `Returned` reach the same final machine and unused choices. The longer
execution includes the ten steps from the signed job-count test. A
resource decline is an allowed return. Acceptance is a separate property.

The file mapping uses a background with zeroed region memory and a
32-byte caller window. The buffer comes from the modeled reads. This
avoids replacing the heap at checker entry. For the two-byte example
the region begins at 6,253,479,219,994. This address is unaligned.
The construction does not establish Linux mmap behavior. It also
leaves the output and exit path and the parallel branch open.

The [selection](delta.json) includes all eleven previous
[file and call modules](../x64-main-joint-ranges-v1/README.md),
plus seven new sources. The [forecast](forecast.json) found 1,710
matching compiler receipts and 18 compiles in a closure of 1,728
modules with 22,922 imports. Use the request plan as the delta base
and the same two origins. Compile this selection once in place of
the earlier, smaller plans.

The [static check](inspection.json) compares the call site, signed
displacement, region constant and return opcode against the pinned
ELF, tests the reserve bounds and exercises 550 small read partitions.
All [85 inspection tests](tests.log) passed. This is separate from
Rocq compilation and kernel checking, both pending.
`full_port_complete=false`.
