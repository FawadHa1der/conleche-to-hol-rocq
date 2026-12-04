# Local held-count interference slice: source-only v1

`rocq/SourceSchedulerQueueActorHeldReadInterference.v` implements the six
local items authorized by the corrected queue/count design v2. It contains
21 explicit proof scripts and one new phase-sensitive `Retained` predicate.
It has not been compiled, dependency-checked by Rocq, kernel-audited, or
accepted as a completed proof. All execution, readiness, proof-acceptance,
and full-port-completion flags remain false.

The authorization is pinned by
`worker-refined-queue-count-root-design-review-v2.json` SHA-256
`447363d62187fb6f6016bf0191cd0802f510451557cd767ee7ecf57fb1e12d27`.
The corrected design is
`WORKER_REFINED_QUEUE_COUNT_DESIGN_V2.md` SHA-256
`9bf0cce596beb75809fb8a406c918f0f9dbd1882dca8bfb3c29718bf9f02b89f`;
its independent design review is
`worker-refined-queue-count-independent-design-review-v2.json` SHA-256
`57d271b01a0b28076b486f2f0d925acde09c4423b531c2f3709ef437c2734283`.
The original design v1, exact correction diff, and all prior source packages
remain unchanged.

## Exact new source claims

| Authorized item | New declarations and proof scope |
| --- | --- |
| Successful count tick identifies its real pending local | `tick_pending` uses global queue Quiet and the actual typed-reference tick to exclude every local except Reading Pending or Counting Pending. `tick_request_fit` obtains the corresponding Get/Modify fit from queue Valid. |
| Acquisition derives protected resources | `acquired_resources` consumes queue Valid and actual successful M.acquire, deriving old owner None, new ownership/Held, and no active transaction before and after the concrete mutex setter. No unowned or final-state premise is supplied. |
| Protected state excludes count writers | `protected_count` derives Safe None and Good for the staged count from actual shared validity and active None. `no_modify_tick` excludes a successful modifying tick; `protected_tick_get` consequently identifies a real pending Get. This permits in-flight readers and does not assert a physical Some cell. |
| Count refresh works at every selected held-read phase | `refresh_frames`, `refresh_control`, `refresh_value`, `refresh_invariant`, and `refresh_coherent` consume the actual tick/observe result and the old held invariant. They derive locals/reference/physical frames, unchanged staged control/value, and same-phase invariant/coherence. No PendingRead or different-ticker restriction is added. |
| Freshness and physical count-reply retention remain distinct | `invocation_clears` derives absence of a stale retained Get reply from the actual invocation. `Retained` requires the actual Returned value only at ResumeRead/DoneRead. `retained_one` obtains this at genuine resume, `refresh_reply`/`refresh_retained` frame it, and `held_read_one`/`held_refresh` combine it with the unchanged old invariant and Coherent. |
| A foreign mutex request has its source-required local guard | `foreign_request_invariant` and `held_foreign_request` require requester≠reader, the requester's actual Returned queue local, and actual M.begin. They preserve the selected reader's invariant/coherence/count reply and concrete locals/count-reference/value/transaction fields. `mutex_coherent` and `mutex_retained` state only the count observations of that setter. |

The module is generic in the existing payload type and all ordinary queue
parameters. It does not import, change, or redefine the refined worker
machine, any old invariant, `L.Step`, or `V.Coherent`. Its complete source
map adds only this module to the frozen 1727-module stop-invariant closure,
giving **1728 modules and 19812 import edges**. Every prior module row, pin,
target and dependency order is preserved; the new target is appended. The
queued 628-module promotion/reflag map and its sources are also preserved.

## Physical preservation is not scheduling authorization

`refresh_invariant`/`refresh_coherent` reason about a real count tick and
observe_count. They are not an assertion that every such tick is selected
by a particular refined task PC. The pending-local/request-fit conclusions
are the missing local facts that a later all-actor task relation can use
with the frozen `R.count_tick` rule. They do not by themselves prove an
exact legacy Pop residual, authorize arbitrary foreign operations, or
establish the full sixteen-rule invariant.

`held_foreign_request` retains the necessary Returned-local guard discovered
in independent design review. A successful raw begin at an ordinary active
Ready(Lock ...) local would not suffice, because changing the mutex phase
without advancing that local can violate its ordinary caller protocol.
The new theorem does not silently replace this guard by raw success or
assume its own resulting invariant.

The current count value is derived through Safe None, actual read-event
semantics and `observe_count` control preservation. Pending retained replies
use the existing reply-event origin lemma; old replies require prior
Coherent, fresh Read replies have the derived current value, and Swap is
excluded. This does not infer current value from a static DoneRead endpoint.
Coherent/Retained premises in local preservation statements are prospective
invariant fields to be established and propagated from entry/invocation;
they are not new assumptions on an initialized completion theorem.

**Outer stop-reference retention is not a theorem of this queue-only
module.** The stop reference lives outside `Q.State`. The module's new
Retained predicate concerns only the physical deferred-count reply.
Preserving the false stop reply throughout HeldCount still requires the
later refined common-runtime setters and task discrimination: queue updates
must frame the outer stop reference, and actual stop calls/ticks by other
actors must frame the selected actor's retained stop reply. The already
existing exact setter equations do not by themselves supply that complete
all-actor history theorem.

## Review and remaining work

Only source parsing, lexical checks, exact statement extraction, source-map
generation, and byte preservation checks are performed here. Independent
source/proof review and actual compiler/kernel validation remain necessary.
The preparation script blocks subprocess creation and proof-lock acquisition;
it never reads active Main execution artifacts.

No initialized worker endpoint, full sixteen-rule preservation, native
reference/thread identity, notification/wake provider, fairness, termination,
constructive holder schedule, old W recurrence, or final checker
correspondence is claimed. The old Entry/Runs-to-C.Step exclusion remains
unchanged. The broader queue/count invariant and source-authorized
false-stop/count decision composition remain later, separately reviewed work.
