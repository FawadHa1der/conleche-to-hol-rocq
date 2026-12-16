# All 2,117 modules compile on Linux

[The result](diagnostics.json) covers 25,872 direct imports and all
selected targets. The driver compiled three new modules and reused
2,114 Linux compiles. A separate [validation](check-origins.log)
checked 26,163 files, with no missing success markers. The build
uses the [print request plan](../agua-elf-print-request-v1/plan.json)
and the [selection delta](delta.json).

## Scope

* Starting at the machine code for main, the prologue and argv setup
  reach the conditional strncmp request. The conditional return lemma
  proves both outcomes of the 32-bit test and the strtol request
  from a compatible service return. It leaves the service result open.
* A separate loop proof follows successful mapping through 180 hint
  calls under an explicit service contract. The prepared sequential
  tail proves queue acceptance and return under its stated premises.
  The actual service bodies, complete path between these fragments
  and parallel execution still require proofs.
* Physical views on a closed prepared heap force persistent handles.
  The pending promotion then decodes the same group. A step that
  actually enqueues preserves earlier EREC records. A whole suffix
  of such steps preserves that group. For and_pin_ok, the remaining
  way to lose a record passes through an actual rci_ci call on the
  ROM walk. The general case, including check_decl, remains open.

## Retries

| Build | Successful objects | Result |
| --- | ---: | --- |
| [v5](../agua-pending-erec-suffix-v5/diagnostics.json) | 2,111 | One allocation-state mismatch and one load arithmetic goal failed. Two dependencies blocked. |
| [v6](../agua-pending-erec-suffix-v6/diagnostics.json) | 2,113 | Main setup witness and append preservation compiled. ld64 remained opaque in the allocation proof. |
| [v7](../agua-pending-erec-suffix-v7/diagnostics.json) | 2,113 | Record-size arithmetic failed. No new object. |
| [v8](../agua-pending-erec-suffix-v8/diagnostics.json) | 2,114 | The declaration footprint compiled. The literal record body still needed unfolding. |
| [v9](diagnostics.json) | 2,117 | Record copy, block copy and the conditional ROM walk all compiled. |

The generic job_frame lemma dropped the concrete image conversion
from a 4 GiB stop to a successful 3.469-second compile at 830,435,328
bytes peak group RSS. Specializing two byte-frame rewrites cut
AguaLELFMainArgv from 60.941 to 11.349 seconds. These are observations
from v5 and v6 on the same Linux instance, including assumption output.

Builds v5 through v9 each have an independent build.retry.xz against
the full v4 archive. [Restoration instructions and verification](../rocq-retry-archive-v1/README.md)
include all file and receipt checks.

All builds here used compile-only mode. The most recent completed
[recursive audit](../agua-elf-return-trace-v2/README.md) still covers
2,062 modules. No new kernel result is claimed. `full_port_complete=false`.
