# Isolate the phase error and decode stored fields

The [plan](plan.json) keeps all seven targets, 2,013 modules and
24,187 imports from [v6](../agua-pending-verdict-v6/README.md).
It changes two proofs. AguaLPendingDriver reduces DriverResult in
the error branch and uses `discriminate Run` to avoid searching
other hypotheses. AguaLEnvPromoteVg transports each array read
along its field equality before decoding, as in the checked
compilation of AguaLEnvRecCi. The 1,333 ELF source and dependency
records retain their audited selection digest.

The diagnostic build and kernel audit remain open.
`full_port_complete=false`.

## Timed results

The [origin check](check-origins.log) verified 1,995 compiles, including
seven new ones. AguaLEnvPromoteVg compiled in 3.30 seconds. The direct
contradiction in AguaLPendingDriver compiled in 12.57 seconds for the
whole module, including 11.10 seconds reporting assumptions. The
previous run stalled immediately before that step. AguaLELFPending
took 52.38 seconds, of which 51.09 seconds were the two reports.

AguaLPendingPromoted failed when the source array of decVG_ext used
a different spelling of the live prefix. The next unqualified
`discriminate`, in AguaLPendingFailure, stalled after the one_low
rewrite. The [manual stop](timed-stop.json) records the worker
identity, last completed command, log digest and SIGTERM at 43.09
seconds. The runner recorded exit -15. No kernel check started.
The [build archive](build.tar.gz) and [new objects](new-compiler-outputs.tar.gz)
preserve the evidence for [the retry](../agua-pending-verdict-v8/README.md).
