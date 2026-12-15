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
