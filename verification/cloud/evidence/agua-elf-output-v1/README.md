# Through the output calls in print_verdict

The [new plan](plan.json) covers 2,030 modules and 24,545 direct project
imports. All 2,013 [earlier entries](../agua-pending-verdict-v10/README.md)
are identical. AguaLELFOutput imports the earlier verdict and extends
its selection by 17 files. Keep the new theorem in a separate module
to preserve the exact sources of the ongoing recursive check. For
development use the Agua compile-only profile with the [completed
origin](../agua-pending-verdict-v9/README.md). The new root requires a
separately reviewed recursive selection. The earlier kernel command
does not check these additions.

## Proposed proof boundary

[Whole image](../../../../rocq/AguaLELFWholeImage.v) reads the entire
pin buffer and the intervening 731 bytes from one file. It compares the
overlay and file pointwise, including installed memory. [Whole guard](../../../../rocq/AguaLELFWholeGuard.v)
uses three preserved memory regions and tracks the output slot in the
same scalar run as the checker. [Output execution](../../../../rocq/X64OutputExecution.v)
extends the decoder where numericDecode fails. Its lift_drive statement
preserves every successful numeric drive, including the remaining bits.

[whole_output](../../../../rocq/AguaLELFOutput.v) starts at the main
CALL with a prepared state, bounded input, saved registers, guard file
and 207 further instruction bytes. The draft follows all six output
calls to the puts or printf PLT entry in up to 25 steps after the JE.
It records the arguments and pushed return address. Tagged errors read
a signed displacement from the reason table or select the fallback.
[LibraryReturn](../../../../rocq/X64OutputReturn.v) requires a return
to this address, restored RSP, loaded code and two stack words.
Under those premises the next at most four steps return the modeled
exit code in RAX. The proof does not supply startup, dynamic linking,
library behavior, output effects or process termination.

## Static checks

The [file comparison](whole.json) reconstructed all 2,711,704 bytes
and checked four loaded regions against 35 relocation stores.
The [output inspection](output.json) matched 55 instructions, 207
bytes, six calls, 160 reason entries, the C strings and both PLT slots.
All [eight tests](static-tests.log) passed, including a mutation of
every post-JE instruction byte. To repeat from verification/cloud with
the original Linux inputs, run

```sh
export X64_CHECKER_ELF=/workspace/.proof-native/recovery/archived-checker-v2.elf
export X64_CHECKER_GROUPS=/workspace/.proof-native/agua-pending-verdict-v9
python3 -B inspect_x64_whole_guard.py --elf "$X64_CHECKER_ELF" --groups "$X64_CHECKER_GROUPS"
python3 -B inspect_x64_output.py --elf "$X64_CHECKER_ELF"
python3 -B -m unittest -v test_inspect_x64_whole_guard test_inspect_x64_output
```

The ELF identification is external evidence. Compilation, coqdep
comparison and recursive kernel verification of these sources are open.
`full_port_complete=false`.
