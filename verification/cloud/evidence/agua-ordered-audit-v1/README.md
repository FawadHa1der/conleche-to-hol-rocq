# Recursive audit of ordered workers, linked queue and x64 paths

The [plan delta](delta.json) against the [request plan](../agua-elf-request-rows-v1/plan.json)
combines 57 targets with 6,002 modules and 77,164 imports. The
[launch](launch-tool-return.json) selects the exact `agua-ordered`
profile after [preflight](preflight.json) and [driver tests](tests.log).
The [input review](inspect-start.log) verified 12,011 inputs to the
recursive checker, including the original entries of the 5,535-module
linked audit and the 506-module x64 read audit. Those closures overlap.

The [worker build](../agua-ordered-workers-v3/README.md) supplied 5,982
matching compiles and the [linked queue](../agua-elf-linked-queue-v3/README.md)
supplied the other 20. The command checks all selected targets recursively.
The profile allows six hours and 14 GiB of sampled group RSS, with
7 GiB of required headroom during execution.

**Recursive check passed.** The [kernel receipt](kernel-receipt.json)
records exit zero on December 16 at 12:38:16 UTC after 6,878.71 seconds.
The [summary](kernel-summary.txt) has four empty assumption categories.
The [independent inspection](inspect-finish.log) verified the complete
request, all 65,254 samples and exactly one visit to each of the 6,002
planned project libraries. The sampled peak was 9,487,118,336 bytes and
the minimum reported headroom was 9,145,085,952 bytes. All six earlier
[checkpoints](progress/index.jsonl) match the completed attempt.

The [compiler lineage check](check-origins.log) hashed 72,284 files.
The [archive](build.tar.gz) was compared to the original workspace.
It excludes compiled objects, which are recoverable from the original
[ordered parents](../agua-ordered-recovery-v1/README.md). The earlier
interrupted driver has no completion receipt. Its unchanged inputs are
covered by the successful larger audits.

The audit checks conditional theorems. A worker visit begins with scratch
open, but the original constructed level-state premise requires it closed.
The separate [conflict proof draft](../../../../rocq/AguaLPendingGraphConflict.v)
explains why those hypotheses cannot justify a live worker. The
[open-worker migration](../agua-buffered-open-draft-v1/README.md) and
the [loaded source build](../agua-loaded-startup-v1/README.md) are
outside this result. Current worker correspondence, reachable installation
effects, resources, actual services and the final audits remain open.
`full_port_complete=false`.
