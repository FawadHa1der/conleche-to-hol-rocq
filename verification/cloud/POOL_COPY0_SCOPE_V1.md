# Source-only whole `pool_copy0` composition

The additive `AguaLArenaPoolCopy0` candidate composes the separately frozen
allocator and embedded-loop proofs. It matches the successful-call direction
of pinned `ConAgua/Arena/PromoteCopy.lean:128 poolCopy0_spec'` at every execution
fuel. The exact `pool_copy0`/Fn1314 and `pool_alloc0`/Fn1312 program lookup facts
and an actual successful invocation are its only public execution premises.

The body proof inspects the real `Call`, applies allocator facts derived from
that call, restores the actual caller-local map, assigns its returned point to
local 2, and applies the loop theorem to the actual embedded `While`. Local 2
is preserved through that loop, so the actual return expression yields the
allocation point. The outer invoke restores all caller locals. Initial local
3 is zero because the literal two-parameter/four-local entry uses `localsInit`.

The final heap equation is
`cp0W (alloc0Mem initial length) (alloc0Q initial) offset length (W 0)`.
Its allocator guards and real header-store bound are conclusions, not supplied
callee contracts. No `PoolOK` assumption is needed for this successful-call
direction. Scratch-mode geometry and old-live slice preservation remain the
separate allocator/Grow0 results.

The ordered copy model reads the current heap at each step. Equating its final
slice to the original payload needs additional address/overlap reasoning. This
candidate does not prove copied UTF-8/query validity, termination or sufficient
fuel, persistent interning, complete promotion/reset, or native correspondence.
It does not discharge whole checker program lookup facts.

The combined target closure includes the old allocator/Grow0 prerequisites,
the frozen loop, and this wrapper; the individual source-only plans remain
unchanged. No compiler, coqdep, kernel checker, native program or proof lock was
used. Independent review, actual dependency reconciliation, fresh compilation,
recursive kernel audit and final scope review remain pending.
