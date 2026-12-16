# Bound the cost of a stalled tactic during development

The [first worker diagnostic](../agua-worker-joint-params-v1/README.md)
spent 300.09 seconds of 412.997 elapsed seconds in one stalled compile.
The other 29 new compiler attempts each took less than 20 seconds.
A 45-second exploratory limit would save about 255 seconds on another
stall of the same length. The observed timing concerns that one build.

Use `--short-trials` only with `--compile-only --keep-going`. It changes
the upper time bound for individual new compiles. It leaves the toolchain,
preflight commands, exact source exceptions, memory cap, reserve, receipt
checks and kernel profiles intact. A verified timeout still fails the build,
blocks dependent modules and cannot supply an object. When an otherwise
valid proof needs longer, omit the option on a new build. Previously
verified compiles remain eligible under the usual origin checks.

The driver binds the option to the immutable identity. Both the live
driver and the offline archive reader compare compiler policies. The
[113 tests](tests.log) include rehashed tampering, mismatched limits,
special source pins, a simulated timeout, refusal in kernel mode and
normal reuse after success.

This is a diagnostic option. `full_port_complete=false`.
