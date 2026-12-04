# Held count value and one source decision — source preparation

Two additional sources are frozen, with no compiler, coqdep, kernel or
shared proof lock used:

- `rocq/SourceSchedulerQueueActorHeldReadValue.v`, SHA256
  `2d7bc0788ff7080dcc54948d39acf5bc3b1ccb5b3d442d29ea21886ee8a8efa8`,
  136 lines and nine proof blocks.
- `rocq/SourceParallelWorkerCountDecision.v`, SHA256
  `d5f6baa2457b9172882bef98ac017ed4fc899f49e563fa924986ba8919ab7544`,
  211 lines and eleven proof blocks.

All five previous drafts and their plans remain unchanged. These are
source-prepared statements, not elaboration or kernel acceptance.
`proof_acceptance=false` and `full_port_complete=false`.

The source is standalone con-leche commit
`e3fd221f1e43826653e210ff725fb2cc3e0d93f0`,
`ConLeche/Driver/ParInstall.lean` lines 562–564, SHA256
`81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787`.
After the second stop reply is false, the source tests the returned count
against zero, calls `cv.wait lock` when zero, then unlocks after that wait
returns. The nonzero case skips waiting and immediately unlocks.

The initial inspection found a real distinction: the static
`HeldReadPhases.Invariant` at DoneRead plus a retained `Returned(inl n)`
does not by itself identify n with the current counter. Typed-reference
`Good` constrains the occupied cell or its current holder, and permits
older Returned replies. That invariant was not strengthened or replaced.

`HeldReadValue` instead derives the missing equality from the actual fresh
read microstep history. Raw Related and transaction=None derive active=None;
this derives count_permit=None and Safe None for all count-reference
threads. The accepted `SourceTypedRefReadOnlyValue.tick` then excludes
modify/swap events. Actual observed count ticks preserve the entire
deferred control, hence the current staged count. `Coherent` is a separate
phase-sensitive history fact: no result assertion before invocation,
retained-reply consistency while pending, and value equality after resume.
The real invocation removes a possible stale returned reply; physical tick
origin and read-only event classification preserve the fact thereafter.

`returned_current` takes the exact actual ReadyRead→DoneRead history and
derives returned value=current staged count, unchanged from the beginning
of that interval, and `TypedRefProtocol.Good` of that value at its endpoint.
It does not assume a whole-read endpoint: the decision companion constructs
the history through `HeldReadPhases.complete` before applying the result.
No claim is made that the physical reference cell is `Some n`: another
reader may hold it. `idle_size` additionally derives the current staged
count equals tree size from the unchanged inactive-stage invariant.

`CountDecision` tests the retained value using `Nat.eqb value 0`; the
`zero_operation` and `nonzero_operation` lemmas expose the exact cases.
Its source Step consumes the existing DoneRead phase and both retained
stop/count replies, then one actual mutex primitive. It has no current
count equality or post-action endpoint premise. The action is constructed
as the actual `M.wait` on zero or `M.unlock` on nonzero. Ownership follows
from existing mutex validity and Held; raw permission follows from active=None.

The zero outcome is `SleepEntered`: the modeled atomic wait releases
ownership and registers the selected actor as Sleeping. This is **not**
a return from the condition wait, and no following unlock occurs here.
The nonzero outcome is `Unlocked`, with the selected actor Released.
Both retain the existing Q.Valid/Quiet and ordinary active-caller protocol,
the exact stop/count references, staged count and outer worker/runtime
fields. `ambient` and `caller` project the constructed action to accepted
physical scheduler and caller-machine instructions.

`complete_decision` constructs at most nine real count microsteps, obtains
the current-count/tree-size equality and physical reply, then derives the
selected next primitive. `initialized_decision` starts from the actual
initialized old-worker history and WaitBoundary. It derives mutex request
readiness and the ordered second stop Get, retaining both possible stop
replies. On false, it constructs count execution and the next primitive,
bounded by twenty modeled steps **from that WaitBoundary**. Successful
acquisition remains an explicit actual primitive condition; no owner-none,
transaction-none, false-result, current-count or output endpoint is supplied
by the caller. True-stop handling remains at the earlier unlock boundary.

The result does not establish wakeup, reacquisition, return from wait,
post-wait unlock, recursive StopBegin, whole nextReady completion or
fairness. It does not allow arbitrary foreign queue/mutex/routing
interleavings or map physical foreign ticks to their outer worker PCs.
The old WaitBoundary remains an origin marker, separate from new phase
data; preservation of every old worker invariant is not asserted. Native
reference/condition-variable identity, platform refinement, final source
correspondence and full recursive port audit remain open.

The seven-target provisional plan is
`worker-count-decision-linux-dependencies-v1.json`, SHA256
`d0183f0177fa05493a193d3650a05b1631c3efae68cb9980d340fc2c1ea543c0`.
The exact pin map is `worker-count-decision-linux-source-pins-v1.json`,
SHA256 `455c14fe3bd5098358bf73c2bf3cc2e56a7eb7cf268d8693b004abf0319dcea2`.
The closure contains 1,722 modules and 19,662 local import edges: 1,715
historical prerequisites and seven source drafts. All 1,717 previous plan
rows are identical, and all 4,440 historical Main sources were rehashed
unchanged. The three newly needed historical sources are
`SourceTypedRefAvailableFrames`, `SourceTypedRefReadOnlyValue`, and
`SourceTypedRefSwapObservers`; these come from the full accepted generic
read-only-reference module, whose old source comment still says draft.
Their immutable Main checkpoint source hashes were checked directly.

Preparation record: `worker-count-decision-source-preparation-v1.json`,
SHA256 `0006809ed147bd4e50a60e6c5b30fd659d21253a30c7315e346074d367bd0e56`.
Source-only reproduction script:
`evidence/worker-count-decision-source-plan-v1.py`.

Root retains the unchanged fresh 1,715-module schedule. If that exact full
origin later passes, the frozen extension driver can validate and reuse
those 1,715 modules in a fresh destination and compile seven additional
modules: four later drafts and three historical prerequisites. Actual
origin result/identity hashes are not yet supplied here. Authoritative
coqdep, full lineage validation, fresh compilation, assumptions inspection
and a mandatory recursive kernel audit of all 1,722 destination modules
remain required. No proof launch or new driver is authorized by this note.
