# Decoded foreign return and continuous control witness

[Compilation](diagnostics.json) covers 2,062 modules, 25,069 imports
and ten targets. [Origin checks](check-origins.log) verified all
2,062 compiles across 25,132 files. Every source and object in the
[previous 2,060](../agua-elf-main-return-v5/README.md) remains in the
selection. The [service return](../agua-elf-service-ret-v1/diagnostics.json)
compiled in 1.76 seconds with 445 dependencies. The
[linked extension](../../../../rocq/AguaLELFReturnTrace.v) compiled
in 45.94 seconds. Both assumptions queries reported closure under
the global context.

* `sequential_body` takes a foreign output body that terminates at
  a fetched RET with the input stack pointer, 24 stack bytes and
  207 output-code bytes preserved. The [instruction proof](../../../../rocq/X64OutputServiceRet.v)
  reads the saved word and derives the next PC and stack adjustment.
  The body must still implement the requested output.
* `sequential_stubs` and `default_stubs` give a single uninterrupted
  decoded execution from the signed job-count load to the caller.
  The GOT deliberately redirects the two imports to existing RET
  bytes at virtual offsets 1499878 and 1500033. The proof bounds
  the extra cost by 56 instructions over the checker bound. It
  identifies the requested bytes and status. The stubs do not print.

The [selection](delta.json) and the independent [service plan](../agua-elf-service-ret-v1/delta.json)
use the [same base](../agua-elf-print-request-v1/plan.json).
Use the agua-return profile for one recursive audit of all ten
targets. The audit, real external calls, startup, the parallel path
and final correspondence remain open.

`full_port_complete=false`.
