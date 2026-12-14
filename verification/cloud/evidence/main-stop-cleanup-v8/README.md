# Worker shutdown through notification transport

The [eighth build](build.tar.gz) authenticated 1,726 previous compiles.
The six [additional compiler outputs](new-compiler-outputs.tar.gz)
cover both queue invariants, the stop invariant and worker frames, and
both notification transports. All twelve receipts and accompanying
evidence hashes matched.

SourceParallelWorkerStopSuffix stopped after 172.77 s when sampled RSS
reached 12,909,731,840 bytes. The cap was 12 GiB and the minimum measured
headroom was 15,199,580,160 bytes. The container recorded no OOM event.
The other five modules and recursive audit did not run.

## Removing repeated nested module aliases

The queue count, main actor and notification transport objects occupy
11.20, 21.36 and 33.06 MiB. The direct aliases of each sum to within 2%
of its size. The next module had aliases for all the main actor, worker
frame, stop invariant and notification modules.

The [diagnostics](suffix-trials.tar.gz) preserve two unsuccessful selective
import syntax experiments and the successful timed compiler experiment.
The latter reuses R, W, C and S from the existing notification transport
and writes the remaining large module paths explicitly. It compiled in
100.21 seconds with 8,398,577,664 bytes sampled peak RSS and a 59,241-byte
object. Both printed assumption contexts were closed. The trial used a
different load path and has no kernel or reusable compiler credit.

The [source comparison](suffix-source-review.json) checks definitions
and statements in the four revised files after expanding aliases. The
next regular build uses the original resource limits and fresh pins.
The cache records cover read-only advice on inactive files. No memory
credit was assigned beyond what the Linux runner measured.
