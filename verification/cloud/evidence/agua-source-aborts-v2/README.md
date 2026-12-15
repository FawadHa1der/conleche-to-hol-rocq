# Every error in the no-verdict set has class zero

The [recursive kernel check](kernel-summary.txt) passed on Linux with
four empty assumption categories. The [plan](plan.json) covers 395
modules and 5,155 direct imports rooted at AguaLNoVerdict.

[AguaLAbortClass.checker_listed](../../../../rocq/AguaLAbortClass.v)
relates all source errors to the literal reason table. The check
uses the low two bits for the class and the other bits for the reason.
[AguaLNoVerdict.checker_nv](../../../../rocq/AguaLNoVerdict.v) proves
that a call to any of the 1,520 selected functions which returns an
error has class zero, for arbitrary fuel, arguments and initial heap.
The [data inspection](../agua-elf-abort-classes-v1/README.md) records
the source inputs. These results constrain errors. They do not prove
successful termination, give the ConRon reason for a failure, or show
that the loaded machine reaches the same result.

The [first attempt](../agua-source-aborts-v1/README.md) supplied 394
checked compiler records. Only AguaLNoVerdict changed. Its normal
compile took 6.94 seconds and both printed results were closed.
The [origin check](check-origins.log) revalidated all 395 compiles.
The [kernel receipt](kernel-receipt.json) covers 797 inputs, 42.41
seconds of checking and a sampled peak group RSS of 1,331,032,064
bytes. [Inspection](inspect-kernel.log) checked the pins, module
closure, command, tool digest, resource policy and summary.

The [build](build.tar.gz) preserves the staged files except compiler
objects. The single [new object](new-compiler-outputs.tar.gz) is
separate. Check both SHA-256 sidecars from the repository root. The
[launch](launch-tool-return.json) and [terminal result](terminal-tool-return.json)
record the actual command and return. The [next plan](../agua-source-pending-v2/README.md)
uses this result for scratch management and failure attribution.
`full_port_complete=false`.
