# Share the transitive assumption traversal for both ROM calls

Use this selection in place of the three unlaunched vector, loop
and [pair](../x64-rom-names-pair-v1/README.md) selections. Keep all
three original targets and add the [assumption report](../../../../rocq/X64RomPairAssumptions.v)
as a fourth target. Its 55 fully qualified theorem names cover every
original query in all 18 proof files in dependency order.

The installed vernacentries.ml maps every supplied identifier to
a global reference. assumptions.ml folds over all those references
in a shared graph. A closed union means every constituent has empty
assumptions. An open or missing report must be investigated before
kernel review. The extra module must compile and the original three
targets must still pass the same recursive check.

The [source check](../../rocq_group_report.py) compared each proof to
the exact [pre-grouping commit](queries.json). Only the final queries
moved. The [planners](compare.py) agree on all [1,695 modules](comparison.json)
and the 24,716 imports. The four [fixture checks](tests.log)
include rejection of an altered report, marker input, output, receipt
or log. Reproduce the pre-compile checks from this commit with

```sh
python3 -B verification/cloud/rocq_group_report.py x64-rom-names-pair-v1 x64-rom-eq-return-v3 ddb689c0176ba8f8faf778de79ccb61574ddd665 X64RomPairAssumptions | cmp verification/cloud/evidence/x64-rom-pair-report-v1/queries.json -
python3 -B verification/cloud/evidence/x64-rom-pair-report-v1/compare.py
(cd verification/cloud && python3 -B -m unittest -v test_rocq_group_report)
```

Run `checked_report` against the actual successful build after
compiler origin review. Preserve any failed attempts. This change
does not alter the toolchain, timeouts or resource caps. No speedup
is assumed until the report compiles and prints a closed context.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,676 verified reuses, 3 new successes,
3 direct failures and 13 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,461 files and the [origin check](check-origins.log) verified
1,679 successful compiles across 22,314 files.

The local slot helpers in X64RomVectorMemory need natural number
arguments. The address proof in AguaLRomNameHistory finished before
its last tactic. X64RomPairFrame reached the end of the second entry
proof but did not finish Qed within 300 seconds. Keep the same limit
and separate the conversions for memory, stack and registers. The
grouped report was blocked, so none of its queries have run yet.

No new kernel credit is claimed. `full_port_complete=false`.
