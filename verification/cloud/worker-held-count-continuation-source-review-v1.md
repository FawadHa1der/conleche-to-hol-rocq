# Combined worker held-count continuation — source preparation

`rocq/SourceParallelWorkerHeldCountContinuation.v` is frozen at SHA256
`04a55ea5df393ed66f7dfe41279627c03a91113c0ef601479540db724fb99d95`.
Its 15 proof blocks are source preparation only. No compiler, coqdep,
kernel or shared proof lock was used. The four earlier drafts and their
plans remain byte-identical. `proof_acceptance=false` and
`full_port_complete=false`.

This additive connector addresses the second operand of standalone
con-leche's `nextReady` at `ParInstall.lean` line 562, pinned commit
`e3fd221f1e43826653e210ff725fb2cc3e0d93f0`. The prior ordered module already
constructs actual mutex request/acquisition and the second stop Get. This
module continues only its false branch into the exact held-count read.

`embed` retains the exact existing worker runtime. Its phase map sends
only the new ordered `CountBegin` to `Reading ReadyRead`. Other ordered
phases remain separate `Outer` phases. Thus there is no extra source action
or fabricated old WorkerPC at the read boundary. `outer_history` embeds
every ordered step, and `accepted_prefix` embeds the accepted old worker
history through that unchanged ordered relation.

`ReadStep` consumes one exact `HeldReadPhases.Step`. It replaces the actual
nested scheduler through the already reviewed `with_queue`, retaining all
other combined-runtime fields. `read_actual` proves the existing queue
primitive; `read_caller` proves the existing caller-machine step using the
real ambient scheduler rule and the record frame derived from raw routing
stability. `read_preserved` retains the full phase-sensitive count
invariant; `read_stable` retains raw mutex, routing, transaction and tree
reference; `read_other` preserves foreign private queue locals.

The exact `Frames` predicate preserves the stop reference, entire worker
table, origin ledger, drain reference, main PC, live state, self/counter
references and caller pending-record table. No function extensionality is
needed: these are the same stored fields after the concrete setter.

`complete` lifts the existing constructive count interval through every
microstep, at most nine steps. Its result has the exact retained count
reply, the phase invariant, full outer-field frames, an actual queue
execution and raw stability. Ordinary active-call protocol is restored at
DoneRead, since the selected returned queue local is no longer active.
The idle mutex remains Held.

`initialized_count` derives the ordered entry from one actual initialized
old-worker history and WaitBoundary. It does not assume ownership,
transaction=None, a false stop result or a completed count endpoint. Mutex
request readiness is derived; actual successful acquisition remains an
explicit primitive condition. Both possible stop replies are constructed.
In the false case, the theorem constructs at most nineteen combined steps
from the old boundary to DoneRead and exposes **both** physical retained
replies in that same final runtime: stop=false and deferred-count=value.
It also retains the original task and its timing/range in the old
WaitBoundary origin marker, independently of the new Reading phase.

This is a finite-schedule existence result for the bounded interval. It
does not establish arbitrary foreign queue/mutex/routing interleavings or
map foreign stop/count ticks to their stored outer task PCs. It does not
prove preservation of every old worker invariant after the new steps.
The zero/nonzero branch, condition wait, wake/reacquire, unlock, recursive
StopBegin, StopWait safety projection, native reference identity, fairness
and whole-worker termination remain open.

The five-target provisional plan is
`worker-held-count-continuation-linux-dependencies-v1.json`, SHA256
`7b347f9d77d69fac97f517c0ea3292d72ed625c9c2904e17ac4ebcafae7cef14`.
Its exact source pins are
`worker-held-count-continuation-linux-source-pins-v1.json`, SHA256
`e9d4130c1964597bc350387acd43512b8599040acba39c1b346142d657e9221f`.
There are 1,717 modules and 19,598 local import edges: 1,712 historical
prerequisites and five drafts. Every previous 1,716 plan row is unchanged,
and all 4,440 historical Main sources were rehashed unchanged.

Preparation record:
`worker-held-count-continuation-source-preparation-v1.json`, SHA256
`b081a9a514637110e19f148c912f77f006223b5f2d97eeca936c5f56c9cff4ea`.
Reproducible source-only script:
`evidence/worker-held-count-continuation-source-plan-v1.py`.

Root owns actual proof scheduling. The already planned fresh 1,715-module
Main replay remains unchanged. If it completes with the exact source,
toolchain, object and full recursive-kernel evidence required by frozen
`rocq_extend.py` (`d68c6f2a…`), its full-origin result and identity can be
explicitly pinned for a fresh destination using this five-target plan.
The expected unchanged reuse set would then be those 1,715 modules, with
the ordered-entry and this connector compiled freshly. That origin does
not exist as an accepted result in this preparation record; no future
receipt, hash or acceptance is fabricated. The driver must still perform
authoritative coqdep reconciliation, complete lineage validation and a
mandatory full recursive audit of the entire 1,717-module destination.
No extension-of-extension, resume or new driver is proposed.
