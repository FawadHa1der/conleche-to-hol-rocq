# Source-classified request through the indirect output jump

The [new plan](plan.json) retains all 2,013 source pins and import
lists of the [live verdict audit](../agua-pending-verdict-v10/README.md).
It includes 37 more modules for a total of 2,050 with 24,877 direct
imports. Use this combined plan in place of the earlier caller and
output development plans. The caller, guard and output drafts now
retain the installed PLT and GOT in the observed states.

[The sequential theorem](../../../../rocq/AguaLELFPrintRequest.v)
starts at the signed job-count load with the prepared Linux stack,
mapped input and heap. One bound covers all choice streams. The
execution follows the sequential path to checker entry, the reply,
the acceptance branch, the output CALL and the indirect jump.
A physical resource exit is still possible. Otherwise the requested
line is determined by the two original L phases. The request retains
the resource condition in the equivalence for acceptance.

* [File data](../../../../rocq/X64OutputData.v) takes explicit file
  slices as premises. It relates each 32-bit signed displacement to
  the UTF-8 message position and the source tag. The [argument
  proof](../../../../rocq/AguaLPrintedArgs.v) checks the terminated
  bytes at RDI, RSI and RDX as applicable to that call.
* [The indirect jump](../../../../rocq/AguaLELFPLT.v) reads one of
  two relocated slots from the actual output state. [The symbol
  selection](../../../../rocq/X64PLTSymbols.v) identifies the ELF
  import, version, library and symbol indices. The concrete address
  comes from the supplied relocation values.
* The [literal regeneration](literals.log) matched all 160 rows and
  eight strings. [21 static tests](static-tests.log) passed including
  changes to every row, the terminators, jump instructions, relocations,
  version records and symbol names. See [linkage details](plt.json).
  Run from `verification/cloud` with the recovered Linux inputs.

```sh
export X64_CHECKER_ELF=/workspace/.proof-native/recovery/archived-checker-v2.elf
export X64_CHECKER_GROUPS=/workspace/.proof-native/agua-pending-verdict-v9
python3 -B x64_output_literals.py --elf "$X64_CHECKER_ELF"
python3 -B inspect_x64_plt.py --elf "$X64_CHECKER_ELF"
python3 -B -m unittest -v test_inspect_x64_whole_guard test_inspect_x64_output test_inspect_x64_caller test_inspect_x64_plt test_x64_output_literals
```

The literal checks do not establish the Rocq theorems. The proof drafts
still require compilation, dependency comparison and recursive checking.
Startup, file loading, allocation, dynamic loader correctness, actual
library output, final exit and the parallel path remain open.
`full_port_complete=false`.
