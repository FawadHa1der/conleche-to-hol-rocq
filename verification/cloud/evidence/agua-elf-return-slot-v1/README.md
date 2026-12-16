# Returning to main's caller after output

[The frame draft](../../../../rocq/X64MainReturnFrame.v) protects the
word following the 328 local bytes and six saved words. It starts at
sp + 384 relative to the initial checker stack pointer. An overlay
keeps it separate from the machine writes allowed by the ABI. The
output PUSH uses sp + 376, and the subsequent CALL uses sp + 368.

[Run](../../../../rocq/AguaLELFPrintRequest.v) now retains this
information through the indirect jump. With a return address at the
job-count load, a library returning to the pushed PC, restoring RSP and
preserving the 16 frame bytes and 207 code bytes supplies LibraryReturn.
From there execution takes at most four instructions to reach the
original caller with the source-classified status. The library premise
mentions neither that address nor the status.

[This selection](delta.json) retains every source and direct import
of the [pending verdict audit](../agua-pending-verdict-v10/README.md).
It selects 2,051 modules and 24,906 imports through seven roots.
The standalone frame selects 437 modules.

From the repository root, reconstruct the provisional inputs in a fresh directory.

```sh
cd verification/cloud
python3 -B rocq_plan_delta.py unpack evidence/agua-elf-print-request-v1/plan.json evidence/agua-elf-return-slot-v1/inputs evidence/agua-elf-return-slot-v1/delta.json
```

This is a source draft. Validation against coqdep, compilation and
recursive checking are pending. The foreign return remains conditional.
Library effects, startup and process exit are open.
`full_port_complete=false`.

[Direct inspection](frame.json) of the archived ELF matched the
save order and stack alignment, caller's slot, all six CALL return
PCs, both PLT jumps, the status writes and the final POP and RET.
All [six mutation tests](static-tests.log) passed. The inspection
covers byte layout and does not execute the library. From
`verification/cloud`, with the pinned file available, run

```sh
export X64_CHECKER_ELF=/workspace/.proof-native/recovery/archived-checker-v2.elf
python3 -B inspect_x64_main_return.py --elf "$X64_CHECKER_ELF"
python3 -B -m unittest -v test_inspect_x64_main_return
```
