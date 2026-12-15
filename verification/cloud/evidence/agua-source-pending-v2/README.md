# Trace pending failures and promotion

This [plan](plan.json) refreshes the [previous selection](../agua-source-pending-v1/README.md)
after the [source error audit](../agua-source-aborts-v2/README.md).
The 1,040 modules, 10,459 import edges and three targets are unchanged.
Only AguaLNoVerdict has a new source digest. The aim is to identify the
actual inner call behind a tagged pending failure, prove the marker
property and preserve the live prefix of pending records on promotion.

First compile against the verified error, driver, reset, anonymous
name and writer origins. Use the [integrated check](../agua-pending-verdict-v3/README.md)
for recursive audit credit. `full_port_complete=false`.

## Diagnostic result

The [failure review](diagnostics.json) accounts for 1,029 successful
compiler records, two errors and nine blocked modules. The [origin
check](check-origins.log) validated all 815 copies and 214 new compiles.
AguaLPendingAbortItem compiled. No kernel ran.

The first error was a field rewrite in AguaLEnvRecCi. Continuing the
independent modules finished the scanner proofs and identified a second
error in the destination test in AguaLPendingProgram. The [build](build.tar.gz)
preserves both logs, the resource records, original controls, all staged
sources and every module marker. The [new compiler objects](new-compiler-outputs.tar.gz)
are separate. Verify the SHA-256 sidecars from the repository root.

The [next build](../agua-source-pending-v3/README.md) changes only
the two source digests behind those failures.
