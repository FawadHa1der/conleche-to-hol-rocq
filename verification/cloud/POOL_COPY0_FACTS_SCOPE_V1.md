These two additive source candidates continue pinned `PromoteCopy.lean`:
`AguaLArenaPoolCopy0Memory` proves memory facts for the existing ordered `cp0W`
model, and `AguaLArenaPoolCopy0Facts` composes them with the already frozen actual
allocator, embedded loop, and whole successful invocation proofs.

The actual-call theorem requires the exact Fn1314/Fn1312 lookups, successful
`pool_copy0` invocation, initial `PoolOK`, scratch top, a live source slice, and
source offset at least `2^40`. The last condition is explicitly present in
upstream `copy0_facts` at lines358–367. Under `PoolOK`, the scratch-top inequality
is equivalent to the upstream nonzero tier test. The strict source-end bound
below `2^41` follows from the initial live slice and pool top bound. Destination
capacity and nonwrapping arithmetic follow from the actual allocator guards.

The memory induction derives unchanged other arrays, all array lengths, byte
arrays and globals. It preserves **optional** `nth_error` observations below
the current destination cursor, retaining the distinction between missing
cells and present zero words. It proves each written word equals the original
input memory's source word: preceding writes target tier zero while every source
address lies in tier one. No source/destination nonoverlap oracle or final heap
equation is supplied.

The scratch wrapper constructs `PoolGrow0` directly from the original memory.
It does not claim that copying is growth from `alloc0Mem`, whose saved frontier
already includes the range being overwritten. Derived growth yields old-live
slice preservation, `PoolSlKeep`, `PoolOK`, the unchanged top/flag, and a live
new persistent slice. Pointwise original-source equality is lifted to exact
`poolWords` and `namePoolBytes` equality. Byte-array/global preservation is proved
separately because those are not fields of `PoolGrow0`. The old-live corollary
also starts from actual invocation and initial conditions, with no supplied
growth, keep, or payload endpoint predicate.

This is a bounded specialization sufficient for cursor-zero scratch copying.
It does not reproduce upstream `cp0W_facts`' complete optional-read equation
for every index of an arbitrary partial interval. It does not newly establish
the complete `ArenaD.grow0` table relations or a distinct tpool interface. It
does not prove source execution termination, fuel sufficiency, copied UTF-8 or
query validity without the separate original payload validity facts, persistent
interning, whole promotion/reset, native correspondence, or full-port completion.

All allocator/loop/wrapper files and the 587-module plan remain unchanged. The
new complete plan has 589 modules and is provisional source analysis only.
Independent source review, actual coqdep reconciliation, ordinary compilation,
recursive kernel audit, and final scope acceptance remain required. No proof
or compiler job was launched while preparing these candidates.
