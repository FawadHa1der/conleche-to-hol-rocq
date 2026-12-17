# Rebuild the signed pin branches and their dependents

Use the [diagnostic proof](../x64-pin-transfer-focus-v2/README.md)
with the [previous selection](../agua-worker-pins-build-v2/README.md).
The [planner comparison](comparison.json) reproduced the full plan
and source pins, retaining all 59 targets and 95,479 imports.
[compare.py](compare.py) also compares the [original source](initial/X64PinNumericBytes.v.txt)
with the new version outside proof bodies, and checks the complete
174-target kernel projection with only the single source hash
updated. The [byte comparison](source-check.log) reproduced all
39 instruction widths, 14 signed transfers, 181 capacity groups,
186 guard branches and the unchanged entry premises.

Run the pinned Python with `-B` on compare.py and source_check.py
from the repository root. Use the [original query checker](../agua-worker-pins-build-v1/pin_reports.py)
with `--preview` for source coverage and `--finish BUILD` only on a
successful, verified compiler origin. Kernel verification is separate.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler result

The [driver](verify-driver.log) exited successfully. The
[archive comparison](verify.json) covered 13,458 files. The
[origin review](check-origins.log) checked 87,105 files for all
6,688 compiles. There were 6,683 verified reuses and five new
compiles. X64PinNumericBytes completed in 2.106 seconds with
515,178,496 bytes sampled peak RSS after the earlier 300-second
timeout. The new proof uses eq_ind_r with the precise decoder
predicate and the existing relative_address equality. The remaining
proofs, instructions and compiler policies are unchanged.

The [15 closed reports](coverage.json) cover 1,605 distinct names
in 324 files. The 14 [earlier reports](../agua-worker-pins-build-v2/partial-coverage.json)
retain their source, receipt, command log hashes and timing lines.
The numeric pin report adds 52 names. The x64 subtotal is 859
names and the worker subtotal is 746.

Under ReaderInputs, the high address bound, the mapped checker text
and TextApart, [mapped_pins](../../../../rocq/X64DriverNumericPins.v)
relates the same stream of choices to numeric execution up to
presize_tables. With matching pins and no earlier target, the
prefix takes 375,322 steps. The proof retains the earlier-target
alternative. Short input and mismatch are local branch results.
Alignment of the next calls with the first anonymous miss remains
open. The [bank proof](../../../../rocq/AguaLPendingRuleBanks.v)
still needs source facts for nonempty tables. Other publishers and
preservation to handoff remain open.

This is a compiler and assumption check. The 174-target recursive
audit and end-to-end correspondence are outstanding.
`proof_acceptance=false`, `full_port_complete=false`.
