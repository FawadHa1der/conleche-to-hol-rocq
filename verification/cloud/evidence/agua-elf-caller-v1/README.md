# Main's job-count branch and source classification

Use the [eight-root plan](plan.json) in place of the unlaunched
[output draft](../agua-elf-output-v1/README.md). All 2,013 inputs and
direct import lists in the [recursive selection](../agua-pending-verdict-v10/README.md)
are unchanged. The new selection has 2,040 modules and 24,726 direct
imports. It adds 27 modules beyond that selection. The new and revised
proofs have not yet run.

[Caller execution](../../../../rocq/AguaLELFCallerOutput.v) starts at
main+0x267 after input reading and memory allocation, with an explicit
stack layout, six saved register values, and the input in R15 and R14.
The sequential branch loads the saved job count, materializes the pin
address and size, takes the signed branch, sets up the remaining
arguments and enters the checker. It then uses the same state through
the request to print. [Phase A](../../../../rocq/AguaLELFCallerReady.v)
covers the other branch to its own CALL only. The signed mode test,
prior frame construction and both targets have [file evidence](caller.json).

The [source classification](../../../../rocq/AguaLELFSourceOutput.v)
starts at the prepared sequential CALL. It relates a live result of
the two original phases to the puts or printf request and status. It
keeps the possibility of a physical resource exit. The argument for
an error reads the signed reason displacement using the bounds and
class obtained from the [original reasons](../../../../rocq/AguaLReasonWord.v).
The [output proof](../../../../rocq/AguaLELFOutput.v) retains the memory
image at the branch and after the final return-address push.

[12 inspection tests](static-tests.log) passed. To repeat from
`verification/cloud` with the recovered pinned files, run

```sh
export X64_CHECKER_ELF=/workspace/.proof-native/recovery/archived-checker-v2.elf
export X64_CHECKER_GROUPS=/workspace/.proof-native/agua-pending-verdict-v9
python3 -B inspect_x64_caller.py --elf "$X64_CHECKER_ELF"
python3 -B -m unittest -v test_inspect_x64_whole_guard test_inspect_x64_output test_inspect_x64_caller
```

These tests compare the image, slots, 68 new instruction bytes and
both CALL targets. The Rocq proofs require compilation and recursive
checking. Startup, reading the file, advice calls, parallel processing,
library effects and process termination remain open.
`full_port_complete=false`.
