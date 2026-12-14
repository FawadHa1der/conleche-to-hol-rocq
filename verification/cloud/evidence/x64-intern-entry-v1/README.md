# Matching pin prefix through entry to intern_reserved_pins

The [Linux build](build.tar.gz) verified 569 prior compiles and compiled
28 additional modules. The 597 modules have 7,701 project import edges.
The recursive check of X64DriverInternCall took 262.71 seconds. Peak
group RSS was 3,818,688,512 bytes. The kernel reported no axioms,
type-in-type dependencies, unsafe fixpoints or assumed positivity.
The kernel receipt SHA-256 is
`02c585f6be849ece5a88244f9d857c27668c09d5cc49a3297059b096766126f4`.
All 34 command receipts, their evidence hashes and the source and object
inputs to the kernel were verified.

## Scope

`X64DriverInternCall.checker_to_intern` continues the [pin comparison](../x64-pin-loop-v1/README.md)
from a physical mode-3 ABI call when the pin prefix matches. The theorem
allows any suffix. It assumes the loaded images and their separation,
ABI and length conditions, and a nonnegative load bias b with
b + 2,383,197 below 2^64. The [instruction inspection and trials](../x64-presize-body-artifact-v1/README.md)
match all 804 presize bytes and 20 caller bytes against the linked ELF.

| Segment | Scalar steps |
| --- | ---: |
| Driver to presize_tables | 375,322 |
| Three presize groups through RET | 89–185 |
| Caller spill, fuel guard and CALL | 4 |
| Total bounds to intern_reserved_pins | 375,415–375,511 |

The exact count uses `presizeSteps input pins`. The bounds follow from
`X64PresizeRun.presize_steps_bounds` and need not be tight. The three
conditional updates concern arrays 5, 28 and 30 with shifts 6, 9 and 10.
The result preserves the relation to the updated source heap through
the stores, restores the stack, returns zero and reaches the next callee
at b + 2,125,256 with R14 equal to 4,611,686,018,427,366,522.

The paired interpreter result retains fuel exhaustion, the length guard
on array 128 and the call to rom_names_to with arguments 0, 51 and 1
on the updated heap. Native execution of the new callee is still open.
Short and mismatched pins retain the earlier ca_error entry result.
The loader, full checker, ISA correspondence and final integrated audits
remain open. `full_port_complete=false`.
