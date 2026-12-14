# Generated checker promotion, scratch reset and slice guards

The [incremental Linux build](build.tar.gz) verified 980 prior compiler
outputs and compiled 39 modules in a fresh directory. The two targets
reach 1,019 distinct modules with 10,501 project imports. All 45 command
receipts and their evidence hashes were checked, including the full
source and object inventory supplied to the kernel.

The recursive check took 369.98 seconds and peaked at 1,743,368,192 bytes
of sampled group RSS. No axioms, type-in-type dependencies, unsafe
fixpoints or assumed positivity were reported. Kernel receipt SHA-256
`6fe752449fb47f074190dacfe8e58d9b8a77d46c0758ddb60bc5e459a71ab635`.

## What the check establishes

- [The promotion proof](../../../../rocq/AguaLArenaNamePromotionActual.v)
  uses simultaneous induction on interpreter fuel for successful
  promote_n and pn_arm invocations. It derives the typed result and
  memory postcondition, including the second probe after recursion.
  The [preceding build](../agua-checker-reset-guards-v11/README.md)
  preserves the first failure and subsequent development trials.
- [The generated checker bindings](../../../../rocq/AguaLCheckerNamePromotionReset.v)
  discharge the program lookups, handle bases and reset code.
  [checker_promote_with_reset](../../../../rocq/AguaLCheckerScratchResetFuel.v)
  takes a starting context, a live name, successful promotion and
  ScratchResetReady on the resulting heap. It derives the actual
  scratch_reset(0) execution at resetFuel and relates the result and
  previously persistent names to their denotations across reset.
- [checker_slice_dispatch](../../../../rocq/AguaLCheckerSliceGuards.v)
  connects promote_slice to its allocator bounds, explicit failures
  and list traversal for capacity below the word modulus. The zero
  traversal budget theorem covers an empty slice and the nonempty
  abort or out-of-bounds cases under the header and room conditions.

Unconditional promotion success, establishment of all readiness conditions
on reachable heaps, general allocation, installation and fold correctness,
and native execution of these functions are outside this audit. The
historical cumulative counts are unchanged. `full_port_complete=false`.
