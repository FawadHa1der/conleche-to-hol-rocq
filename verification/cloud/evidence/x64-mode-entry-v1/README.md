# The inlined mode-3 branch and its 14 scalar instructions

[checker_driver_to_check_a](../../../../rocq/X64CheckModeEntry.v) follows
the original external call for 10,957 scalar instructions. It combines the
[10,943-step dispatch](../x64-prologue-v4/README.md) with the successful
mode-3 path to the first instruction at ca_f_check_a.

The theorem uses the previous caller, size, length and placement conditions.
It extends the unwrapped bias bound through b + 1,844,407. It requires two
additional loaded byte slices [0,31) and [56,89) relative to ca_f_check,
separated from the allocation and external stack window. It proves that
the setup writes and both return-address pushes preserve these bytes.

* The stack limit is read from the physical table. The remaining distance
  is 1,073,741,816 bytes, which suffices for the 16-byte guard.
* The two mode comparisons read global 8. Mode 3 takes the first inequality
  branch and falls through the second one. The fuel check, release of
  the temporary stack slot and tail jump all execute in the scalar model.
* The endpoint has RDI = 0, fuel 4,611,686,018,427,387,900, preserved
  caller saves and memory, the same return word, and the incoming ABI for
  the generated one-argument AguaCheckerInlinedFn0174.
* [generated_check_mode_three](../../../../rocq/AguaLCheckModeThree.v)
  reduces execution of the generated AguaCheckerInlinedFn0173 body with
  positive fuel to the actual invocation of check_a with zero. Its equation
  preserves callee errors and describes the returned list and local slot.
  The combined theorem uses the value in RDI for that exact invocation.

The equation quantifies over the program used for lookup. It neither
assumes nor proves success of check_a. Linking the name to the full program,
executing the callee, proving compiler and source correspondence through
the body, covering other paths, and establishing loader and hardware
correspondence remain open.

The [pinned artifact inspection](../x64-prologue-v4/mode-bytes.json) checks
the complete 139-byte dispatcher and every assembly line and branch target.
The [15 tests](artifact-tests.log) include direct comparison of both Rocq
byte lists with the two slices and a live comparison against the pinned ELF.
The diagnostics archive retains early source, conversion and scope failures
and two 20-second stops before the successful isolated compiles. It omits
duplicated dependency objects and generated .glob files.

The runner compiled six modules and checked the origin of 399 earlier
compiles. The recursive kernel check covered all 405 modules and 5,354
project edges. It took 158.86 seconds, peaking at 3,308,912 KiB. All four
assumption categories were empty. The kernel receipt SHA-256 is
`1a2b878a00197bce2c2b8d21fbd9c2fd61af91310469b67a36e891a5fe948eb0`.
