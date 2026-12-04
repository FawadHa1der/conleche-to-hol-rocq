# Exact-source pending compiler caps on Linux

`rocq_extend_partial_v3.py` is a separately named resource-profile revision of
frozen953 `rocq_extend_partial_v2.py`. No earlier proof driver/helper, source,
source plan, receipt, or certificate changes. The only execution-policy changes
are six exact module/source pairs in `LINUX_PENDING_SOURCE_PINS`: the four string
push modules and `AguaLFrontTypedStringQuery`/`AguaLFrontTypedStringLoaded` receive
1 GiB RSS and45 seconds. Each hash equals the frozen repaired879 complete pin map.
Exact CoreGrowth474f retains512 MiB/45 seconds. A historical pending module at
any other digest retains384 MiB/45 seconds, including crossed module/hash pairs.
Ordinary modules remain4 GiB/300 seconds; dependencies1 GiB/120 seconds;
whole-target recursive kernel4 GiB/3600 seconds; reserve7 GiB and sampling0.1s.

The whole profile and exact source pairs are bound into request/identity/result.
Independent expected-policy replay remains in place for compiler markers/raw
receipts, dependencies and kernel, including rejection of internally consistent
forged request/receipt/marker policy changes. All previous source/object/toolchain
checks, dependency closure, transitive invalidation, complete lineage, unchanged
original evidence, and four empty-assumption requirements remain mandatory.
The only permitted origin is the actual passed partial583 certificate; stopped
879 attempts and prospective results are not origins. A retry uses a fresh build,
reuses exactly583, recompiles296 and recursively audits the whole879 closure.
No resume, chained extension, synthetic certificate, or new certifier is added.

The measured second stop was Query at384 MiB: sample413786112 bytes, elapsed
0.720 seconds, ample measured headroom27658420224 bytes, and empty compiler log.
Its previous153 successful new compiles plus583 reuse markers are retained in
`evidence/push-writer-repair-v3-resource-stop-v1/actual-stopped-build.tar.gz`, with
a complete file-hash inventory, terminal result and raw receipt facts. There was
no recursive kernel audit. CoreGrowth had passed at the separately reviewed512
MiB cap; this revision does not change that allowance.

The stopped run also observed baseline `ScanSurrogateLookahead` compilation at
1009500160 sampled RSS bytes (~962.7 MiB). These Linux observations motivate a
bounded supervised trial for the six exact pending sources; they do not predict
peak demand or prove1 GiB sufficient. Historical Mac caps are not portable Linux
thresholds. The unchanged runner still requires headroom at least cap plus7 GiB,
monitors live headroom/process-group RSS, and stops only the verified own job.

38 fake-only tests passed. They cover all six exact source dispatches, cross-name
and wrong-hash fallback, CoreGrowth unchanged, explicit whole profile recording,
and internally rehashed policy forgery refusal, alongside the previous lineage,
source mutation, unsafe kernel and no-resume checks. No real proof tools or
shared lock were used by the author. Root and independent source review must
clear the frozen candidate before a separately scheduled retry.

`proof_acceptance=false` and `full_port_complete=false` remain required. A future
compiler/kernel success still needs independent receipt and correspondence review.
