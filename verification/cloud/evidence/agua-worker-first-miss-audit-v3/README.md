# Paused by request during the 195-target check

On 2026-12-17 the terminal connection was lost. Polling session 6919
returned `Unknown process id 6919`. The original monitor, driver and
kernel survived. On the user's pause request, the [one-time observer](pause.py)
matched their three process identities and command vectors against the
[launch](launch-tool-return.json), [driver start](driver-start.json)
and checker request. It sent SIGTERM by pidfd only to that checker.
Never rerun the observer. [The observation](pause.log) is distinct from
a terminal tool return. No replacement terminal return was created.

The [monitor](driver-exit.json) recorded the driver's real exit code 1
and wait status 256. The checker returned -15. The [pause review](inspect-pause.log)
verified all 15,450 inputs, the kernel request and receipt, the four
compiler origins and 7,855 samples. The kernel ran 1,027.442 seconds,
started 645 project libraries through AguaCheckerInlineBatch056 and
issued no context summary. Minimum headroom was 8,453,480,448 bytes,
above the 7 GiB reserve. This was a requested interruption. The
[earlier stops](../agua-worker-first-miss-audit-v2/README.md) were
resource stops.

The [snapshot review](inspect-prefixes.log) matched the first prefix.
The [archive](build.tar.zst.sha256) contains the full saved logs, receipt,
control files, staged sources, source plan, pins and compiler markers.
It was compared against the native build with tar, excluding only .vo
objects. Keep all four original compiler builds. The two materialized
input files matched the staged copies before relocation into
`/workspace/.proof-native/recovery/plan-inputs/agua-worker-first-miss-audit-v3`.
To replay the start inspection with the original Linux workspace,
materialize the same two files under an absent inputs directory first.
The [plan](PLAN.md) and [next steps](../../RESUME.md) describe the bindings.
No progress snapshot can resume coqchk mid-pass.

`recursive_kernel_checked=false`, `proof_acceptance=false`,
`full_port_complete=false`.
