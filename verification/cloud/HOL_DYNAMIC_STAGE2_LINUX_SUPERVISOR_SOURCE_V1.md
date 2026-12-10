# Stage2 Linux supervisor source candidate

This is an additive source implementation of the separately requested
supervisor extension. No process, resource, toolchain, archive or proof payload
was observed or executed while preparing it. Python tests use fictional
records and selected pure source definitions. The operational adapter was not
imported or run. `full_port_complete=false`; all actual runtime/provider/origin
and final acceptance anchors remain null.

The earlier G04 source packet and its initial drafts are unchanged. Its exact
35 load order,31 mathematical sources and two mathematical audit controls are
unchanged. This successor replaces only the three inert process templates
(separate bootstrap, admission and terminal controls). The eventual census
remains36 fresh compiles, one link/baseline replay and35 dynamic loads.

## Implemented source

- `hol_stage2_linux_supervisor_v1.py` is a pure three-role state machine. It
  checks exact PID/start-time/parent/executable identities, the sole permitted
  inherited-group→SID=PGID=PID transitions, complete descendant/adopted/group
  membership, summed owned-union RSS, per-group RSS, raw host/cgroup memory,
  deadlines, disk floor, fresh ACK samples, actual zombie wait status, parent
  reaping and final no-survivor evidence. Unknown children/groups, PID reuse,
  reversed transitions, missing observations and protocol errors latch failure.
- `hol_stage2_linux_runtime_contract_v1.py` decodes complete LF-framed
  BASELINE/POSTAUDIT/TERMINAL state records, enforces their ordering around the
  exact13-label audit, binds embedded earlier states, invokes the existing
  pure146/37/46 audit consumer, and checks measured R0+the frozen exact35 unit
  sequence. The old446/481 counts are never inferred.
- `hol_stage2_linux_runtime_v1.py` contains the separate OS adapter source. It
  keeps the exact shared lock `/workspace/.proof-linux/proof.lock`, checks the
  selected unchanged `linux_job.py` hash before loading its memory/subreaper
  helpers, launches one baseline with an explicit complete environment, and
  maintains a dedicated resource/identity sampling thread. It records raw
  samples/events and exclusively publishes fsynced protocol files. It uses
  PID file descriptors and start-time guards for cleanup, captures actual
  wait statuses, distinguishes termination-only discovery from admission,
  retries cleanup while keeping the live lock handle, and never writes into
  a preexisting unowned evidence directory on refusal.

The adapter does not change `linux_job.run`, its process-group restriction,
its shared lock, or its ordinary receipt schema. Compile/link/metadata jobs
continue using the unchanged runner. Runtime receipts have a distinct schema
and report only runtime collection, never proof acceptance.

The runtime process receives exactly the supplied environment through
`subprocess.Popen(env=...)`; it inherits no ambient environment. Its reviewed
future argv is the absolute OCaml runtime plus baseline bytecode. This direct
runtime launch is explicit in the candidate and must be bound by the concrete
runtime reviewer; compiler commands retain the original `env -i` pipeline.

## Additive control protocol

Active successor templates are in
`evidence/hol-dynamic-stage2-linux-supervisor-source-v1/controls-v3/`.
`template-lineage-v1.json` binds each one to its unchanged predecessor bytes.
They remain inert until independently reviewed concrete configuration exists.

The terminal control now emits complete POSTAUDIT state in the proof child
and waits for `terminal-fork-ack.txt`. This resolves the earlier circular
ordering: the host can validate the complete exact audit and actual post-state
before allowing the terminal fork. The terminal child emits a separate full
state which must equal POSTAUDIT before receiving shutdown authority.

Each nested parent also waits for a nonce/request-digest/PID-bound reap ACK
before `Unix.waitpid`. Thus the supervisor first observes the actual zombie's
PID, start time, parent, group/session and Linux wait-format exit status. It
then permits the real parent to reap it and verifies the parent report and
child's disappearance against a complete validated sample. A process-written
`exit=0` file alone is insufficient. The baseline's final status is collected
by the supervisor's own wait. The observed statuses and parent identities are
retained even if a later input check fails.

The lifecycle is BASELINE observation → start ACK → proof identity/setsid →
admission ACK → exact audit+POSTAUDIT → terminal-fork ACK → terminal identity,
state and registry → shutdown → terminal zombie/reap → proof zombie/reap →
baseline zombie/actual wait → final empty owned set. There is no load queue,
stage3 request, extra mathematical unit or general permission to create groups.

## Resources and failure behavior

The candidate retains the proposed1GiB global owned-process RSS cap,7GiB
effective reserve,8GiB disk floor,1200-second runtime and7200-second generation
budget. Every ACK requires fresh full identity/resource evidence and
headroom≥cap+reserve. Live samples require headroom≥reserve and sum RSS over
the deduplicated entire owned union. The source enforces a complete-sample
gap of at most0.1 seconds; the adapter targets half that interval to leave
collection time. This is a stronger explicit gap check than the old runner's
sleep interval, not a reservation or an unsampled-peak guarantee. Actual
feasibility is unmeasured and requires a bounded reviewed trial.

Full process tables may include unrelated kernel rows with zero group/session
or start ticks. Those rows do not confer admission. Admitted roles require
positive stable start time and their exact authorized group/session identity.

Failure forbids all later ACKs. Cleanup discovery can include unexpected task
descendants solely for termination; it never expands proof admission. An
unrelated process entering an owned group is a refusal, not authority to kill
that unrelated process. PID reuse is never retargeted. Nested statuses already
observed before failure are retained; newly adopted waitable children are
bound to their retained zombie identity before reaping. Failure collection
requires terminal status/reap coverage of every recorded owned and termination
identity, including the launched baseline. Stopped/continued statuses do not
count as terminal exits.

If failure occurs in the parent's `waitpid`→report-publication gap, cleanup
can retain `host_held_zombie_then_absent`: the independently observed original
zombie identity/status, the already authorized reap, and later complete-table
absence. This is failure-only collection and explicitly does **not** invent a
parent success report. Successful collection still requires the exact parent
report. Pending reap evidence is rechecked throughout cleanup, including after
direct waits. Signal handlers only record failure flags; they cannot throw
through cleanup/finally and accidentally release the shared guard.

Cleanup may exceed the proof deadline to stop and reap workers; that is
recorded as failure and cannot extend proof authority. The lock remains held
while cleanup is incomplete, including initialization failures after a launch
attempt. Journal errors cannot suppress signals/waits. A failure to durably
write cleanup evidence downgrades the result to evidence-incomplete; a missing
receipt cannot become success. The caller still must collect the external
supervisor terminal status. The internal receipt leaves
`external_supervisor_exit_collected=false`.

## Review and remaining activation requirements

Independent source review found real defects in the initial candidates:
incomplete failure wait coverage, raw-log ordering/binding gaps, permissive
line separators, stale ACK/resource samples, reap-table resource bypass,
fault/publication ordering, stale evidence writes, and cleanup races. Original
source snapshots, failing fictional tests, later regression runs and reviewer
notes are preserved under `independent-review/`. The final frozen disposition
is a source review only; it is not a Linux run or proof receipt.

Public `activate` always refuses, and there is no CLI. The inner adapter
implementation is for review; `_validate_binding` checks shape and bytes but
does not implement the missing semantic binder. A future concrete binder must
independently authenticate accepted342 provenance, current complete provider
and interface closure (including Dynlink and supervisor interpreter/library
dependencies), exact sources/objects/commands/environment, root-approved
generation origin/time budget, independent source review and root activation.
It must bind every prerequisite descriptor semantically, not merely accept
files bearing expected hashes or boolean claims.

The complete runtime receipt consumer and independent outer terminal
collector also remain prerequisites. They must reconcile raw durable journal,
samples, protocol files, stdout, source/input before/after observations,
statuses and resource policies with the pure state machine. No actual binding,
interface/provider identity, measured R0, state delta, process lineage,
terminal status, resource admission or result is supplied by this packet.
Compiler compatibility and real Linux behavior remain untested. Operational
readiness and execution authorization therefore remain false.
