# Stage the recursor and capacity work together

The [worker draft](../agua-worker-rule-recursor-v1/README.md) and
[capacity draft](../x64-rom-capacity-prefix-v1/README.md) share
1,495 modules. The [source comparison](comparison.json) reduces
8,176 module entries in two standalone plans to 6,681 distinct
entries with 95,289 imports and the same 55 roots. All 6,673 prior
compiler results are [selectable](profile-forecast.json).
The runtime driver must still check both coqdep reports, all
source pins, the exact compiler inputs and each matching origin.

## Checking traversal order

An initial comparison filtered the merged order to just the x64
files. This differed at zero-based index 179 because the worker
target visited a shared import earlier. The [current check](compare.py)
reconstructs each standalone traversal from its own ordered targets
and the merged edges. It requires identical file locations, hashes
and ordered direct imports. It separately compares the entire new
order and source pins byte for byte with a full source traversal.
The earlier combined selection must retain its order too.
The [regressions](tests.log) cover a shared dependency visited
early, altered imports, wrong sources, unreachable modules,
root changes and incorrect original traversal.

## Kernel coverage

If all compiler and assumption checks pass, the resulting origin
could replace two origins in the [pending plan](../agua-worker-eq-audit-v1/README.md).
The proposed larger selection has 170 targets, 7,642 modules and
15,292 kernel inputs. Its restriction to the original 167 targets
matches all 7,634 planned modules. Both ways of assembling the
larger graph yield identical plans and source pins. Preserve the
earlier proposal and use a separately pinned profile and a single
full recursive audit of the new graph. Neither proposal has run.

From the repository root use the pinned Python with `-B` to run
`test_compare.py -v` and `compare.py` in this folder. Recreate
the inputs with `rocq_plan_delta.py unpack` using the original
agua-elf-request-rows-v1 plan via the agua-output-report-v1 delta.

`proof_acceptance=false`, `full_port_complete=false`.

## Assumption checks

The [preview](reports-preview.json) covers all 1,505 qualified names
in 318 files, grouped into 12 commands. The [tests](reports-tests.log)
reproduced the exact terminal ranges and receipts of the ten groups
already compiled, including all 44 history names. From the repository
root, set `d=verification/cloud/evidence/agua-worker-capacity-build-v1`
and use the pinned Python with `-B "$d/test_reports.py" --previous -v`.
The two new groups await compilation. After verifying a successful
compiler origin, use `-B "$d/reports.py" --finish BUILD` from the same
repository root to verify all 12 against the actual selected artifacts.

## Compiler outcome

The [monitor](verify-driver.log) recorded exit 1. The [archive](verify.json)
matched the original tree and the [origin review](check-origins.log)
verified 6,680 successful compiles, including all seven new x64 files.
The sole failure was line 249 of AguaLPendingRuleRecursor.v. The
arithmetic tactic in prepare did not establish the bound. No module
was blocked. The original bytes are also available in the [next
selection](../agua-worker-pins-build-v2/initial/AguaLPendingRuleRecursor.v.txt).
Only compiler results with verified individual receipts can be reused.
The complete 12-group report and recursive audit remain open here.
