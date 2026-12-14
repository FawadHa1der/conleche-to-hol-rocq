# Allocating name slices in the ConAgua L interpreter

Rocq 9.2.0 recursively checked 202 modules and 2,322 project import edges.
The 46.9-second kernel check reported no axioms, type-in-type dependencies,
unsafe (co)fixpoints or assumed positivity. Independent readback verified
the sources, objects, compiler receipts and 9,733 tool and library hashes.

The first 194 objects originated in the [694-module build](../fresh694-linux-v1).
Another five, including the list execution theorem, came from successful
compiles in [v2](../agua-name-slice-v2). The final run rechecked those 199
compiler receipts and compiled the fuel, slice and persistent-name proofs.
The kernel receipt in `build.tar.gz` has SHA-256
`4e619e2043fa38b750d462f6399ce4b0d1c33256167eb32d729e65d8df0ef2b4`.
Both build archives and the diagnostic archive were compared to the
original directories. The v2 failure concerned the remaining word length.
The proof now uses its unsigned range. Diagnostics also preserve the
tactic and constructor errors corrected before the final run.

## Scope

[The list model](../../../../rocq/AguaLArenaPromotionList.v) unrolls all
three generated EREC lists and keeps the actual element calls and errors.
[The fuel theorem](../../../../rocq/AguaLArenaPromotionFuel.v) combines
successful bounded child calls into sufficient interpreter fuel for a list.
[The allocating caller](../../../../rocq/AguaLArenaPromotionSlice.v) derives
the allocator result and exact list selection from a successful invocation.

[The constructive result](../../../../rocq/AguaLArenaPersistentNameSlice.v)
starts from code lookups, physical capacity and header bounds, a source
range below the old top, tier-zero words, nonzero source fuel and an
interpreter budget. It derives successful execution of the allocation,
every element and the complete slice, with the top increment, prefix,
write interval and copied words. This does not cover recursive scratch
promotions, typed denotation or the entire checker. Those are separate
obligations. `full_port_complete=false`.
