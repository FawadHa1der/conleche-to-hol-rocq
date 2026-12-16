# From the entry of main to its first foreign call

The [ELF inspection](setup.json) accounts for all 598 bytes between
stack allocation and the job-count test. It finds 156 instructions,
26 branches and 14 calls. Two incoming branches reach the job-count
test. The initial slot count in this ELF is 180, so the zero-count
shortcut cannot justify skipping the loop.

The following Rocq drafts have a narrower scope.

* [The prologue](../../../../rocq/X64MainPrologue.v) now preserves
  memory outside the six saved words. The [ELF entry](../../../../rocq/AguaLELFMainPrologue.v)
  exports that property on the original seven steps.
* [Argument selection](../../../../rocq/X64MainArgv.v) covers the
  first 38 bytes of the interval. [The composed trace](../../../../rocq/AguaLELFMainArgv.v)
  starts at main. It branches on signed argc after ten instructions.
  For argc at least two it reaches the strncmp PLT entry in 16
  instructions, passing argv[1], the address of `--jobs=` and 7.
  The result includes the exact call state, saved words, caller return
  address, comparison return address and live image. Besides the file
  slices and entry frame, this arm requires the argv[1] pointer read
  outside the image and save area and a readable CALL slot. No read
  of the pointed-to string, foreign return or symbol resolution follows.
* [The hint block](../../../../rocq/X64MainAdvise.v) covers the last
  44 bytes separately. It branches on the unsigned aligned range and
  can issue the madvise request. The jump following a service return
  is a separate step. The [range comparison](advise.json) samples
  seven bases at each of 180 slots.

The middle 516 bytes include option parsing, input access, memory
allocation and the loop counter. They and the service behavior remain
open. No proof connects main entry to the checker yet.

The [24 tests](tests.log) include rejection of a change to each of
the 598 bytes. Reproduce from the repository root with
`X64_CHECKER_ELF` set to the archived ELF.

```sh
cd verification/cloud
python3 -B inspect_x64_main_prologue.py --elf "$X64_CHECKER_ELF"
python3 -B inspect_x64_main_setup.py --elf "$X64_CHECKER_ELF"
python3 -B inspect_x64_main_advise.py --elf "$X64_CHECKER_ELF"
python3 -B -m unittest -v test_inspect_x64_main_advise test_inspect_x64_main_setup test_inspect_x64_main_prologue test_inspect_x64_main_callee_saves test_inspect_x64_main_return test_inspect_x64_caller
```

The [combined plan](delta.json) unpacks against the
[request plan](../agua-elf-print-request-v1/plan.json) to 15 roots,
2,088 modules and 25,443 direct imports. All 2,062 entries in the
return trace selection are unchanged. Compilation and recursive
checking of the extensions are pending. `full_port_complete=false`.
