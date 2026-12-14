# Driver through the inlined pin loop

The [incremental Linux build](build.tar.gz) authenticated 548 prior
compiles, compiled thirteen more modules, and recursively checked all
561 in 361.79 seconds. The source graph has 7,019 project import edges.
Peak child RSS reached 3,821,760 KiB. The kernel reported no axioms,
type-in-type dependencies, unsafe fixpoints or assumed positivity.
Its receipt SHA-256 is
`0fa5e965c5d7f2f55e206f1a0e8bf782ac33fdafcb271b44211ca15da6100af6`.

## Native and source results

The theorem `X64DriverPinStart.checker_driver_through_pins` starts from
a physical mode-3 ABI call. It uses the [11,934-instruction driver through
cap_check](../x64-cap-body-v1/README.md) and the [177 loaded pin-loop
bytes](../x64-pin-artifact-v1/README.md). All instruction fetches use
the current memory. The branch for a short buffer is taken after reading
the length from the descriptor at R15 + 1,488. The matching path reads
the input byte using the pointer at R15 + 24 and the expected byte at
R15 + 21,507 + i. The expected ROM suffix agrees with both staged literals.

| Input | Native endpoint | Total scalar steps from driver entry |
| --- | --- | ---: |
| Length below 21,375 | ca_error entry | 11,942 |
| Enough bytes, first mismatch at zero-based index j | ca_error entry | 11,954 + 17j |
| Full prefix match, with any suffix | ca_f_presize_tables entry | 375,322 |

On the matching path the guard takes seven instructions. Each iteration
takes seventeen, including the index store and fuel decrement. The final
loop test, local store, fuel guard and CALL take six more. At the callee,
R14 is 4,611,686,018,427,366,523. The return word points to the instruction
at b + 1,844,626. The heap is represented in the new memory. A loop frame
preserves RSP and all memory outside the index word. The exact entry
stores and final store and push are exposed for the next composition.

The paired source theorem uses the actual inlined program and arbitrary
caller depth k + 3. A short buffer aborts with zero. The comparison budget
is k + 2. A mismatch aborts with zero when j is strictly below this budget.
A full match resumes at presize_tables when the budget exceeds 21,375.
Otherwise the source exhausts fuel. Its stack-depth measure and the
decreasing native counter are recorded separately.

The premises include supplied code images, physical memory and placement
conditions, and a nonnegative load bias b with b + 2,382,393 below 2^64.
This eighth decoder handles the pin slice. Neither target function has
executed its first instruction at these endpoints. The loader, ISA
refinement, complete checker and end-to-end correspondence remain open.
`full_port_complete=false`.

The [diagnostics](diagnostics.tar.gz) preserve compiler trials, including
the earlier failures, proof sources, logs and receipts. Copied objects
are excluded. The formal result requires the separate recursive check.
