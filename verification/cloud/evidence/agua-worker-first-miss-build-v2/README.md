# Numeric path through the first miss

The [retry](comparison.json) changes three proof bodies, retaining
all statements, imports, assumption commands, graph edges and target
order from the [first attempt](../agua-worker-first-miss-build-v1/README.md).
The [original files](initial/) and both attempts' compiler evidence remain.
The reviewed 45-second diagnostic mode found two more issues.

The compiler checked X64ProbeNumericMiss in 1.992 seconds and
X64ReplyResult in 0.816 seconds. Both previously timed out after
300 seconds. Giving reader_then both predicates avoids unfolding
the path to infer them. The result proof handles the three upper
cells by applying the prior load equalities explicitly.

Five further x64 modules compiled. The ordered theorem extends
the original numeric run through the first anonymous miss with
104 further steps from the first rom_names_to. The return target
may intervene earlier. The endpoint comparison retains the true
residual stream for each strict order.

The [monitored run](driver-exit.json) failed. X64ReplyStatus timed
out at the move following the last result store. The worker proof
of entered passed, then bigger required explicit argument states.
The [archive](verify.json) matched all diagnostic inputs and
logs, with the seven [new outputs](new-compiler-outputs.tar.gz.sha256)
preserved separately. The [origin review](check-origins.log)
verified 6,766 successful compiles. There were 23 blocked modules.
The [partial report check](partial.json) verified 1,788 names
in 25 closed commands. There is no complete grouped x64 result yet.

Run the pinned Python with `-B` on [compare.py](compare.py),
then [reports.py](reports.py) with `--preview`, and [partial.py](partial.py)
at this revision with the original builds. Keep all previous attempts.
No new recursive result. `proof_acceptance=false`, `full_port_complete=false`.
