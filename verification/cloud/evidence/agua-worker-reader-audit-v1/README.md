# Recursive audit of the worker and ROM scan results

The [target roster](selected.json) keeps all 94 roots of the
[effects audit](../agua-effects-audit-v2/README.md). The first seven of
the [21 integrated targets](../agua-worker-reader-joined-v1/README.md)
are already in that roster. The 14 additions require 85 new modules.
The [source comparison](replan.log) reproduces the 108-target plan
with 7,117 modules and 96,572 imports. All 3,927 common modules
have identical source hashes and imports in both input plans.

Reconstruct the driver inputs in a fresh directory from the repository
root with

```sh
e=verification/cloud/evidence
d="$e/agua-worker-reader-audit-v1"
python3 -B verification/cloud/rocq_plan_delta.py unpack \
  "$e/agua-elf-request-rows-v1/plan.json" "$d/inputs" "$d/delta.json" \
  --via "$e/agua-output-report-v1/delta.json"
```

The [start check](inspect-start.py) binds the 7,032 + 85 assignment,
14,242 kernel inputs, execution policy and ledger to the actual driver.
The [finish check](inspect-finish.py) requires six matching command
receipts, a successful kernel exit, a unique visit to every selected
project library and four empty assumption categories. The joint
14 GiB RSS limit, 7 GiB reserve and six-hour deadline are unchanged.

No correspondence or whole-port completion follows from the audit.
The new reader proofs still require ABI and installed code assumptions,
and the joint parameter proof still requires worker invariants and
temporary reads. `proof_acceptance=false`, `full_port_complete=false`.

The [forecast](forecast.json) hashed 89,936 origin files and found a
matching receipt for every selected module. The [100 tests](tests.log)
include profile roster, ordering and source mutation checks. These are
preflight results. The driver repeats its receipt checks before the
kernel invocation.

## Recursive check passed

The [kernel receipt](kernel-receipt.json) records 6,833.514 seconds,
61,515 samples, 11,387,494,400 bytes peak group RSS and a minimum
15,348,862,976 bytes headroom. Both the [driver](verify-driver.log)
and [terminal tool](terminal-tool-return.json) exited zero. The
[finish review](inspect-finish.log) verified all six receipts and
exactly one visit to each of 7,117 project libraries. The
[11 earlier snapshots](inspect-prefixes.log) match the original trace.
All four [assumption categories](kernel-summary.txt) are empty.

This request has 108 targets and 96,572 imports. The kernel consumed
14,242 inputs, reusing 7,032 compiler results from the effects build and
85 more from the joined worker and reader. The [origin check](check-origins.log)
revalidated all 7,117 results across 89,706 files. The [archive](build.tar.gz)
was compared with the completed build, excluding object copies, and
[hashed](build.tar.gz.sha256). To reconstruct the provisional source
inputs use source-plan.json and source-pins.json from that archive.

The numeric reader now reaches rom_name + 470 at tick 168 from the first
anonymous lookup miss. ReaderInputs and placement of span and scanBlock
remain hypotheses. The ordered parameter proof retains the initial
worker conditions and raw temporary-read premises for infer and whnf.
The newer copy preparation, mapped-text and reduced worker drafts were
outside this request. No final correspondence follows.

`recursive_kernel_checked=true`, `proof_acceptance=false`,
`full_port_complete=false`.
