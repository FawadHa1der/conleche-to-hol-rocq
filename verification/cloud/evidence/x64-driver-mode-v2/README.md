# Driver guard and first mode call

Rocq checked 13 modules and 49 project imports recursively. The incremental
build verified the original Linux compiler receipts for ten unchanged objects
from [v1](../x64-driver-mode-v1) and compiled the three new driver modules.
The recursive audit passed with all four assumption categories empty. The
kernel receipt SHA-256 is
`f44fb133999ca1945bf25d939cbf2da1924681dad6ad5896f90f841d483a82c2`.

[Entry cases](../../../../rocq/X64DriverEntryCases.v) uses the unsigned size
in R9. With the image loaded and a readable caller return word, the small
case declines in six steps. With the caller and scratch memory described
by `EntryMemory`, the other case takes eleven steps to the first callee.
[The mode theorem](../../../../rocq/X64DriverModeBytes.v) adds `ModeFits`,
`ModeImage` and `ModeFrame`. The total 17 steps end at the entry of
`ca_setup`. They write 3 to [R8+42976], preserving the saved words, caller
stack location and both code images. The scalar execution reads instructions
from the current data memory after each store.

[ELF inspection](../x64-driver-mode.json) checked the 140-byte driver slice,
38-byte mode slice, relative destinations, immediate values and relocation
targets in the pinned binary. Reproduce with
`python3 verification/cloud/check_x64_driver_entry.py --elf PATH_TO_CHECKER --assembly ../upstream-con-agua/checker.s --include-mode`.
Loading, ISA correspondence, continuation through setup and the remainder
of the checker remain open. `full_port_complete=false`.

The v1 archive preserves the initial failed fetch rewrite. The diagnostics
archive includes a missing transitive import, an interrupted compiler at the
first frame application, and the timed diagnostic compiles after the repair.
The final build explicitly unfolds the interpreter and applies the store
frame theorem with its arguments supplied. No diagnostic object enters the
checked build. The complete build and diagnostic archives were each compared
to the original directory with `tar -dzf`.

Independent review checked the instruction interpretations against the
pinned binary, both target closures and all 13 object and source pairs.
It traced the ten imported objects to the successful v1 receipts and checked
all 95 evidence files of the 19 commands across those receipts and this run.
