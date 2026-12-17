# From the second traversal to intern_ls

The [byte comparison](ls_bytes.py) checked the [33 bytes](bytes.json)
starting at virtual address 2125364 in the pinned executable against
linked block 223, assembly, layout and the Rocq literal. The fifth
instruction branches to ca_exhausted or a sixth instruction calls
ca_f_intern_ls. The return address is 2125397 before relocation.

The [source draft](../../../../rocq/AguaLReservedTail.v) expands the
rest of the actual reserved-pins body. All four siblings receive the
same depth. The guard inspects the head word or its default, and a
wide result aborts with zero. Slots 52, 53 and 54 receive list, zero
and sort. Slot 0 receives one. The proof uses size preservation to
justify the bounds only on the reached heaps with room.

The [continuation](../../../../rocq/X64DriverRomLs.v) takes the same
machine state and unconsumed input bits from the second return. It
retains earlier stop paths, the exhausted branch before CALL, the
bounded callee simulation, source error and return cases and stack
restoration on a normal return. The reported machine segment ends
at the callee exit, before the guard on its return word.

The [source comparison](comparison.json) agrees on 1,710 modules
and 25,003 direct imports, extending the [paired draft](../x64-rom-pair-report-v5/README.md)
by seven files and the [46-name report](queries.json). No compilation
or kernel credit. Any corrections to the predecessor require a new plan.

`proof_acceptance=false`, `full_port_complete=false`.
