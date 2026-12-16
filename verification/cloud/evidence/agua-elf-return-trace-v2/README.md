# Recursive audit of the prepared sequential return

The [kernel receipt](kernel-receipt.json) records exit zero at
04:48:02 UTC on 16 December after 6,651.33 seconds. All four
assumption categories in the [context](kernel-summary.txt) are
empty. One `coqchk -o` invocation visited all 2,062 project libraries
exactly once across ten targets. The [compiler lineage](check-origins.log)
revalidated 25,161 files for the 2,062 reuses. No source was recompiled.

[The final review](inspect-finish.log) verified the 4,131 request
inputs, command, resource policy and 64,140 samples. Peak sampled
RSS was 8,796,594,176 bytes. The minimum measured headroom was
11,397,382,144 bytes. The [kernel inspection](inspect-kernel.log)
includes the log and receipt hashes. The [driver](driver.log) and
[terminal result](terminal-tool-return.json) also passed.

## Scope

The [return proofs](../../../../rocq/AguaLELFReturnTrace.v) start at
the signed job-count load on the prepared sequential path. The body
theorem requires a foreign output service with a specified frame
before RET. The continuous example redirects both output imports
to RET bytes and does no printing. The result extends through the
return to main's caller. Startup, real service behavior, process exit,
parallel execution and full correspondence remain separate obligations.

This run includes the unchanged [2,013-module verdict audit](../agua-pending-verdict-v10/README.md),
and with it the 1,333 modules of the earlier interrupted attempt.
That attempt has no terminal result. The new audit also includes the
569 linked checker, 423 main CALL, 1,040 pending source and 395 source
error modules. These selections overlap.

## Reproduction

[The launch](launch-tool-return.json) waited for the identified
independent worker build to finish. Its failure did not affect
the [return compiler origin](../agua-elf-return-trace-v1/README.md).
[The launch script](after-worker.py) records instance-specific identities.
Use the same source selection, origin and `agua-return` profile to
reproduce the check in a fresh directory.

The [archive](build.tar.gz) contains the driver controls, exact plan and
pins, source snapshots, reuse markers, all command evidence including
the kernel log and samples, and result. The [checksum](build.tar.gz.sha256)
is relative to the repository root. Original compiler objects remain
in the contributing build archives. Use [inspect-start.py](inspect-start.py)
and [inspect-finish.py](inspect-finish.py) with the restored native tree
and matching controls. The launch plan also unpacks from [the delta](delta.json)
against the [request plan](../agua-elf-print-request-v1/plan.json).

`full_port_complete=false`.
