# From the external call through the call to ca_f_check

[checker_driver_to_check](../../../../rocq/X64CheckerDispatch.v) runs the
driver on the mode-3 success path. It composes the 24 guard steps and 10,904
setup steps from [ca_enter](../x64-checker-entry-v1/README.md) with 12 entry
steps and 3 fuel and call steps. Each decoder uses the actual predecessor
state and reads current memory. The result covers 10,943 scalar instructions
and stops before fetching the first instruction at ca_f_check.

The initial state must satisfy the physical AbiCall, driver allocation and
signed length bounds, loaded code images and placement conditions. In
addition to the previous images, the caller supplies 62 bytes at ca_enter
separated from the allocation and the stack interval [sp−24, sp+8). The bias
is nonnegative and b + 1,844,268 must fit strictly below 2^64. There is no
successful run, matching Host, pre-established fuel or heap representation
premise. The result establishes all of the following.

* The mode-3 initial heap is represented by the concrete memory.
* IncomingABI holds for the generated zero-argument AguaCheckerInlinedFn0173.
  The declaration is imported from AguaCheckerInlinedPart005. The separate
  name lookup in AguaCheckerEntry is outside this audit.
* The caller saves, frame bounds and table register hold. RSP is stackHigh
  minus eight. R14 holds 4,611,686,018,427,387,901 units of fuel.
* PC is b + 1,844,268. The pushed word is the internal return address
  b + 1,763,536. The outer setup CALL returns to image offset 55.

[entry-bytes.json](entry-bytes.json) compares the prologue and CALL bytes,
ELF symbols, assembly and relocation ranges. [mode-bytes.json](mode-bytes.json)
also identifies the next 14 instructions in the mode-3 branch. This second
comparison is artifact evidence only. The ELF loader, hardware model,
decline and recovery paths, checker-body execution and the correspondence
to the high-level source remain open.

Reproduce the comparisons with the pinned upstream checker ELF at $ELF.

```sh
python3 -B verification/cloud/inspect_x64_enter.py --elf "$ELF" --assembly con-agua-hol-light/artifact/checker.s
python3 -B verification/cloud/inspect_x64_check_mode.py --elf "$ELF" --assembly con-agua-hol-light/artifact/checker.s
X64_CHECKER_ELF="$ELF" python3 -B -m unittest discover -s verification/cloud -p 'test_x64_*.py'
```

All 14 inspection tests passed with the ELF comparison enabled.
The earlier [trampoline](../x64-prologue-v2/README.md) and
[CALL](../x64-prologue-v3/README.md) failures remain recorded.

The full recursive check covered 399 modules and 5,236 import edges.
The runner compiled eight modules and authenticated 391 earlier compiles.
The kernel ran for 157.57 seconds, peaking at 3,324,044 KiB. All four
assumption categories were empty. The kernel receipt SHA-256 is
`8532be33e49ab13cdca70c28f067393c6003444ae98885b362d6de1ab798111c`.
