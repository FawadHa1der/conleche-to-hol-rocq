# Open and fstat in the pinned x64 caller

[Instruction execution](../../../../rocq/X64MainFstat.v) covers nine
instructions, 31 bytes at RVA 1498378. [The return contracts](../../../../rocq/X64MainOpenReturn.v)
cover the negative descriptor branch, saving the descriptor and job
count, the first fstat request and both result branches. The jobs word
and buffer start at offsets 40 and 48 from the incoming open CALL slot.
These results assume compatible foreign returns, preserved registers
and an owned spill slot on the success path. File contents, system calls
and region setup remain open.

Both x64 modules compiled. The [static inspection](fstat.json) and
[45 tests](x64-tests.log) include 58 binary mutations and 28 source
mutations of the new edges. Run with X64_CHECKER_ELF set to the
pinned image.

[The same build](diagnostics.json) reused all 2,851 previous compiles.
The allocation pattern proof left a list case open in
AguaLPendingBlockCheck. Three dependents were blocked. The exact source
is in the [verified archive](restore.json). See the [retry](../agua-pending-block-check-v2/README.md).
`full_port_complete=false`.
