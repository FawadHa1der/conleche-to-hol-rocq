# Classify the original option bytes and isolate inductive checks

The [compiler diagnostic](diagnostics.json) passed all 2,133 modules
and 26,149 imports. [Origin verification](check-origins.log) checked
26,432 files. The six new compiles include the following results.

* [classify](../../../../rocq/AguaLELFMainCompare.v) links the 16
  instructions from main to the strncmp request, the actual prefix
  bytes in pre-call memory and the two successors of a compatible
  external return. Under the zero-result contract for the bounded
  byte comparison, low EAX is zero exactly when the original seven
  bytes equal `--jobs=`. This uses the real loaded option literal.
  It does not implement libc.
* [The argument continuation](../agua-pending-two-writers-v1/README.md)
  reaches the open request under explicit return frames. Reading an
  argv pointer from the returned memory still needs a preservation
  argument to identify it with the original pointer.
* [pin_kept and localize](../../../../rocq/AguaLPendingIndResidual.v)
  establish preservation through and_pin_ok and isolate any remaining
  loss to a concrete check_ind_decl invocation. The proof follows the
  ROM calls, including the eleven stores that rule out wrapping a rule
  record past the physical pool. The check_ind_decl case remains open.

The [source-row selection](../agua-pending-source-match-v2/README.md)
and this build share 2,007 identical modules. Their union has 2,848.
This is a compiler result only. The latest recursive audit still
covers 2,062 libraries. `full_port_complete=false`.

## Reproduction

For either build unpack delta.json against the [print request
plan](../agua-elf-print-request-v1/plan.json). Restore build.retry.xz
against the [v4 base](../agua-pending-erec-suffix-v4/build.tar.gz)
with the [archive tool](../../rocq_diagnostic_archive.py), using the
digest in archive.json. The [restore result](restore.json) compared
the output to the live build. Newly compiled objects are in a
separate archive. The original origin selection and launch arguments
are in [the launch record](launch-tool-return.json).
