# Match accepted queue entries to the parsed source

[The frontend](../../../../rocq/AguaLPendingFrontend.v) starts from
an actual successful phase A handoff and the input length bound.
It constructs the prepared witness, including the empty queue and
reserved names, from the same parse and preparation calls.

[The tail-call proof](../../../../rocq/AguaLELFQueuedRows.v) composes
the [prepared-row argument](../agua-pending-source-match-v1/README.md)
with the sequential execution from the signed job count to print_verdict.
The accepting register pair is related to one common handoff, ordered
source rows, pending positions, checks and final memory. A prepared
row may originate in the prelude. The contract does not imply a bijection
with user declarations. Unconditional promoted decoding, checking
semantics, startup and real I/O remain open.

[The combined plan](delta.json) unpacks against the
[original request rows](../agua-elf-request-rows-v1/plan.json).
Its 16 targets cover 5,303 modules and 67,553 imports. It contains
all 2,101 suffix modules and all but AguaLInstallRowName from
the prior 5,259-module plan. Dispatch uses local offset calculations.
Separate name interpretation remains part of full correspondence.

[The read-only forecast](forecast.json) checked 30,083 origin files.
Of 5,303 modules, 2,491 have selectable compiler receipts. The budget
of 2,812 fresh compiles includes the 39 suffix extensions above the
return-trace build. With those 39 in place, the queued source theorem
adds 2,768 compiles and the other output rows add five. Prefer the
smaller selection for early diagnostics. Reproduce from the root with
the named origins restored. The saved summary omits the large
`pending` and `new_by_target_set` lists.

```sh
cd verification/cloud
EV="$PWD/evidence"
N=/workspace/.proof-native
python3 -B rocq_reuse_forecast.py --profile agua --prefix "$N/opam/conleche-linux" \
  --plan "$EV/agua-elf-queued-rows-v1/delta.json" \
  --base-plan "$EV/agua-elf-request-rows-v1/plan.json" \
  --source-root "$N/linux-generated" --source-root "$N/checker-byte-groups-v1" \
  --source-root "$N/checker-link-segments-v3" --origin "$N/agua-elf-return-trace-v1" \
  --origin "$N/main-stop-install-drain-v1" --origin "$N/agua-checker-reset-guards-v12" \
  --origin "$N/linux-push-writer-repair-v4" --origin "$N/x64-anonymous-v1"
```

These are draft proofs and a forecast. Compilation, kernel checking
and final correspondence are open. `full_port_complete=false`.
