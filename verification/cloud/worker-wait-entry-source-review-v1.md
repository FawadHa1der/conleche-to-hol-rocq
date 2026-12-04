# Ordered worker wait entry — source preparation only

The frozen new source is `rocq/SourceParallelWorkerWaitEntryPhases.v`, SHA256
`b3c3329f48366e8b05fa3d770cdf342abb458b5708248e57c3491900553a61e9`.
It has 20 proof blocks. No compiler, coqdep, kernel or shared proof lock was
used. Independent source review and actual elaboration remain pending.
`proof_acceptance=false` and `full_port_complete=false`.

The source follows standalone con-leche
`e3fd221f1e43826653e210ff725fb2cc3e0d93f0`,
`ConLeche/Driver/ParInstall.lean` lines 561–562, source SHA256
`81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787`:
lock first; then evaluate `!(← sc.stop.get)`; evaluate `sc.deferredN.get`
only after the retained stop reply is false.

`State` stores the exact existing worker `W.State` and a separate new phase.
`old_prefix` embeds every accepted old worker step without changing its
definition. `WaitBoundary` remains an origin marker in the old worker table;
new phases are explicitly not asserted to exist in that old PC datatype.
The new phase sequence is `LockBegin`, `LockPending`, `StopBegin`,
`StopPending`, then either `CountBegin` or `UnlockBegin`.

`with_mutex` updates the actual nested scheduler via the existing
`W.queued`/`IdleMutex.apply_mutex`; `with_stop` updates the actual
`W.common.stop`. Both retain worker tasks, origins, drain reference and main
PC. Exact frame lemmas preserve the raw count reference through those
updates and through branch selection. `idle_physical` maps actual mutex
operations into the existing caller machine through the real ambient
scheduler rule; `stop_physical` maps physical reference history steps into
the existing caller machine. Count entry is a new local administrative
selection, whose validity uses the reviewed held-count phase invariant; it
is not falsely projected through the old Free-only queue entry rule.

`initialized_ordered` starts from an actual initialized old-worker history
and actual selected `WaitBoundary`. It derives returned queue control,
ambient queue validity, stop-reference goodness and availability, and mutex
request readiness from the prior two source-prepared availability modules.
The theorem requires only the actual successful acquisition primitive at
the requested mutex, not an owner-none premise. Acquisition then derives
Held and transaction=None from the existing raw invariant. This success
condition deliberately makes no eventual-acquisition claim.

`stop_complete` constructs the second stop Get from actual invocation plus
at most five primitive ticks. No whole-Get execution or finished endpoint
is an input premise. Its retained boolean reply controls the branch. On
false, `count_entry` derives the exact frozen `HeldReadPhases.Invariant`
over the same combined scheduler. True instead reaches `UnlockBegin` with
no count activation. The constructed interval is five administrative/lock/
invocation/branch steps plus the tick count, at most ten steps. No extra
tick is assumed after the physical Read transition, which already retains
`Returned(inl value)` in `SourceTypedRefProtocol.tick`.

The interval does not claim arbitrary foreign outer-worker scheduling:
stop ticks may physically progress a foreign holder, but mapping those
ticks to that actor's outer PC is still open. It also stops before count
completion, condition wait, wake/reacquire, unlock and recursive StopBegin.
It does not prove preservation of all old worker invariants after new
steps, native reference identity, fairness, worker termination or final
port correspondence. Existing accepted invariants and sources are intact.

The new four-target provisional plan is
`worker-wait-entry-linux-dependencies-v1.json`, SHA256
`d0da3aa83a3f314c24f9db633774f9e35c507756763cb20a0fc2fa19c6fcf44d`;
the exact pin map is `worker-wait-entry-linux-source-pins-v1.json`, SHA256
`83a7311a1e76b9e9d7bd4e36f88ba434c97249711a7aa8f6784115cc75ad9ebc`.
The closure contains 1,716 modules and 19,576 local import edges: 1,712
historical Main prerequisites and four new source drafts. All 4,440 sources
in the immutable Main checkpoint were rehashed unchanged. The previous
three-target plan and all three source hashes are unchanged.

The source-only preparation record is
`worker-wait-entry-source-preparation-v1.json`, SHA256
`e7f769c7f6729b8ed075dfaab2c865a267da23ee9d47a3eaf7056cc059a0ec82`.
Its reproducible source-only script is
`evidence/worker-wait-entry-source-plan-v1.py`.

After independent review, root can schedule a fresh b640 replay using the
new plan and pins in a new build directory. This command is unexecuted;
root must choose resource limits after current cgroup admission and owns
the serial proof slot:

```sh
source verification/cloud/activate-linux.sh
python3 verification/cloud/rocq_fresh.py \
  --plan verification/cloud/worker-wait-entry-linux-dependencies-v1.json \
  --source-pins verification/cloud/worker-wait-entry-linux-source-pins-v1.json \
  --prefix "$OPAM_SWITCH_PREFIX" \
  --build ../.proof-native/worker-wait-entry-linux-fresh-v1 \
  --compile-rss-gib 12 --audit-rss-gib 16 --reserve-gib 7
```

Actual coqdep reconciliation, fresh compilation, assumption inspection and
the entire new closure's recursive kernel audit are required. Historical
Mac objects and source review are not acceptance substitutes.
