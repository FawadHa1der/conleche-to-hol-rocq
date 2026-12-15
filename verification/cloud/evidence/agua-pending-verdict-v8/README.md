# Explicit phase failure and grouped assumptions

The [plan](plan.json) retains the seven targets, all 2,013 modules,
24,187 direct project imports and the original ELF closure. The
[v7 diagnostic](../agua-pending-verdict-v7/README.md) identifies
both proof repairs. Use the exact source array with decVG_ext and
the contradictory Run hypothesis in the failure path.

In seven files, one Rocq `Print Assumptions` query per module names
all the original roots together. The [comparison](check_groups.log)
recovered the same 18 names in the same order. To repeat the
[check](check_groups.py) at this revision, run
`python3 -B check_groups.py /workspace/.proof-native/agua-pending-verdict-v7`
from this directory. The compiled source copies in the v7 archive
are sufficient for this comparison.

Rocq 9.2.0 maps all names to global references in
`vernac/vernacentries.ml` and traverses them with a shared accumulator
in `vernac/assumptions.ml`. A closed report covers every listed name.
A nonempty report requires investigation by root. The recursive check
of every target remains mandatory. No kernel or correspondence credit
is claimed. `full_port_complete=false`.

## Compiler result

The [origin check](check-origins.log) verified 2,009 successes across
23,956 files. There were 1,998 copies and 11 new successes, including
the pending driver paths, the protected image and the return through
X64MainTail (0.93 seconds). AguaLELFTailImage failed at line 116 on
the name Bool.orb. The [operator stop](timed-stop.json) targeted only
X64PrintGuard after 58.62 seconds. The last completed proof command
followed immediate_step, before applying xor_step. The compiler exited
with signal 15, so the driver stopped on an unexpected compiler failure.
No timeout or source error was assigned to this interrupted module.
The last two modules were unattempted.

The [build](build.tar.gz) and [new outputs](new-compiler-outputs.tar.gz)
have separate checksums. The [retry](../agua-pending-verdict-v9/README.md)
uses orb and constrains reduction in the guard proof.
