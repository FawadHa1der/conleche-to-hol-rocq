# Mode 3 reaches the capacity checker

Rocq recursively checked X64DriverCapCall and X64LoadedCapCheck with
538 modules and 6,602 project import edges. The runner authenticated 532
earlier Linux compiles and performed six fresh compiles. The complete
recursive kernel check passed in 171.24 seconds with all four assumption
categories empty. The recorded child RSS high-water mark was 3,568,544 KiB.
The kernel receipt SHA-256 is
`6adcc8eee29654c18ff4d9be19ec8537fdae8ce612651cb4cf28dcbffae5df16`.

## What the theorems establish

- `X64DriverCapCall.checker_driver_to_cap_check` extends the [previous
  10,957 steps](../x64-mode-entry-v1/README.md) by nine actual scalar
  instructions. Both guards, the 56-byte stack reservation, argument spill,
  fuel decrement and CALL execute from current memory. The driver theorem
  assumes a physical ABI call, signed buffer bounds, enough allocation,
  loaded images and placements, and a nonnegative load bias b with
  b + 1,844,449 below 2^64. It derives the new code separation from the
  initial allocation and stack conditions. No successful call is assumed.
- At instruction 10,966 the next fetch is at b + 1,825,663. The saved
  return address is b + 1,844,449. The stack pointer decreased by 64,
  the spilled argument reads back as zero, R14 contains
  4,611,686,018,427,387,899, and the represented heap is preserved.
- `AguaLCheckModeProgram.at_check_a_run` supplies the three full-program
  lookups, residual interpreter state, fuel and error cases in the pinned
  1,819-function inlined program. `AguaLCheckLoadedCapacity.after_capacity`
  proves that the first nested source call returns zero on the initialized
  mode-3 ABI heap and resumes the actual check_a tail at the caller depth.
  The proof covers all 181 slots and five final guards. It also proves
  natural capacity bounds without allocating the arrays in the prover.
- `X64LoadedCapCheck.at_cap_guard_reads` applies to the physical entry
  predicate with the checker table. That table equality follows by
  definition for the driver's ABI layout. Each slot and final guard has
  its correct length at the physical R15-relative address. The source
  result and the physical entry theorem compose through this predicate.

## Evidence and limits

The [42-byte extraction](check-a-call.json) includes both signed branch
targets and the signed CALL. The [body inventory](cap-body.json) independently
compares the next 6,615 bytes, assembly, both staged programs and table.
All [27 tests](artifact-tests.log) ran with X64_CHECKER_ELF pointing to the
pinned Linux binary. The mutation tests include skipped bytes, relocation
overlap, altered transfers and the Rocq prologue literals.

The [earlier failure](../checker-loaded-capacity-v1/README.md) and the
diagnostic archive are preserved. A partial diagnostic directory lacked
a dependency before executing any compiler. A local stack bound lemma
removed an unrelated 74-module dependency. The diagnostic archive retains
the short timeout and the isolated interruption during R14 conversion,
the subsequent rewrite failures and the corrected trials. It excludes
copied objects. Only the complete [build](build.tar.gz) receives kernel credit.

The native body still needs execution through its 968-instruction success
path and the relevant failure paths. The remainder of check_a, loading,
the full compiler and ISA refinement, and final correspondence stay open.
`full_port_complete=false`.
