# Source-only embedded `pool_copy0` loop

`rocq/AguaLArenaPoolCopy0Loop.v` is an additive candidate for the exact `While`
embedded in generated `AguaCheckerSourceFn1314`, corresponding to pinned
`ConAgua/Arena/Promote.lean`'s `copy0Loop` inside `poolCopy0`. There is no
standalone callable `copy0Loop` entry. `pool_copy0_literal` checks the enclosing
two-parameter/four-local function, including its real `pool_alloc0` call.

The candidate's `cp0W` performs `max(length-j, 0)` ordered word copies. Each
iteration reads the current heap, as the upstream recursive model does. It
does not assume source and destination are disjoint. Both source address and
destination address retain the existing word operations; only the loop counter
increment is proved nonwrapping while `j < length`.

The body theorem starts from an actual successful `step`, extracts the checked
load and destination store bound, and derives the exact write, counter increment,
and preservation of every local other than local 3. A fuel induction over the
actual `exec` loop then proves a normal result, the entire `cp0W` final heap,
and that same local frame. The terminal model equation follows from the actual
false guard. No final heap, model equation, decoded instruction, or successful
callee contract is supplied as a premise.

This module does not yet compose the allocator call with the embedded loop,
prove `pool_copy0`'s whole-call result, establish newly copied slice/query/UTF-8
validity, prove termination or fuel sufficiency, execute promotion or scratch
reset, or relate the result to native code. Its 211-module dependency plan is
provisional source analysis. No coqdep, compiler, kernel checker, or native tool
was run. Independent source review and ordinary Rocq elaboration remain pending.

All old allocator, Grow0, typed-name, x64, and historical evidence files retain
their frozen bytes. This is a distinct source snapshot and does not promote the
overall port's completion status.
