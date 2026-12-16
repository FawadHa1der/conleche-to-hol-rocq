# Focused HOL diagnostics for rows 128–133

The [selector](diagnose_batched.py) shares one prerequisite sequence
across four groups of related theorems. Each proof still has its own
original quotation and ordered dependency list. A failed proof blocks
its dependents. The remaining independent cases continue. No target
or prerequisite from this diagnostic advances the accepted registry.

The [six source tests](tests.log) cover nine selections, mutations and
the explicit union of targets. Four separate runs would execute 586
proof initializers and 2,410 event pairs. The combined case selects
40 distinct targets and requires 231 initializers and 687 pairs.
This saves three startup sequences. The counts measure the generated
workload. Timing requires an actual run. The per-command deadline and
memory contract are unchanged.

The files in this directory are snapshots. Use the original relative
layout under `/workspace/.proof-native` with the pinned dependencies.
From `verification/cloud` run the checks with

```sh
export PYTHONPATH="$PWD"
root=/workspace/.proof-native
python3 -B "$root/hol-speed-next/test_batched.py" -v
python3 -B "$root/hol-speed-next/diagnose_batched.py" --case all --trace --independent \
  --candidates "$root/hol-fast-after-127/equality-c" \
  --candidates "$root/hol-beyond-110/structural133/candidate"
```

Execution requires the separate `--execute` option. `full_port_complete=false`.
