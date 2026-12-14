# Mode 3 through the successful return from cap_check

The [incremental Linux build](build.tar.gz) recursively checked
`X64DriverCapReturn.checker_driver_through_cap_check`. The dependency graph
contains 548 modules and 6,771 project import edges. It reused 538 authenticated
compiles and compiled ten new modules. The kernel ran for 290.73 seconds.
Its child RSS high-water mark was 3,994,884 KiB. The four categories for
axioms, type-in-type, unsafe fixpoints and assumed positivity were empty.
The kernel receipt SHA-256 is
`dc03474b1ae489fa9495f550775236ff1a0b4abe94d54cb2457966a7dd90e319`.

## Verified execution

Starting from the [10,966-step entry](../checker-loaded-capacity-v2/README.md),
the body adds 968 actual instructions to reach 11,934 in total. The entry
subtracts eight from RSP. There are 943 steps for the 181 slot checks,
20 for the five remaining length checks, and four for the zero result,
jump over the unused block, stack restoration and RET. The saved return
address is read from the incoming CALL slot. RAX is zero and the next PC
is b + 1,844,449. Memory and vector registers are unchanged across the
body, with RSP advanced by eight from callee entry. RBX, RCX and the
final flags are unconstrained by the return contract.

The theorem uses the actual bytes and derives the fetch equations from
current memory. It transports the initial image through the earlier stores
using code separation. The proof handles both choices of undefined AF
after each AND. Its slot test uses unsigned wrapping subtraction for the
cons tables. The length premises follow from the physical table and loaded
heap at entry. The same theorem includes the full inlined interpreter's
zero return and unchanged heap on that input for every positive source fuel.

## Artifact and scope

The [literal extraction](elf-literals.json) binds the 6,615-byte slice
to the pinned checker ELF. The kernel proves equality between those
literal octets and the body assembled from the matched groups, tail and
epilogue. The [generator](../../generate_x64_cap_groups.py) checks the
assembly and staged inputs. The [32 tests](artifact-tests.log) include
single-bit changes at every byte position and swapped guard order. An
independent disassembly review matched 969 instructions, one skipped on
success, including all 186 abort targets.

The [diagnostics](diagnostics.tar.gz) preserve trial sources and logs
including timeouts, failed byte-slicing and register-frame proofs, and the
successful repairs. Copied object files are excluded. Only the complete
build has recursive kernel credit.

The result retains the physical ABI, allocation, buffer, load-bias and
image-placement premises. The seventh decoder handles this body. Full ELF
loading and instruction-set refinement remain open. The taken abort paths,
the rest of check_a and the external return are outside this result.
`full_port_complete=false`.
