# Check rule insertion and the pin loop after the capacity build

This [source comparison](comparison.json) extends the [first combined
selection](../agua-worker-capacity-build-v1/README.md) by seven files.
It preserves the existing dependency graph and all prior targets.
It matches the full 6,688-module traversal and all 95,479 imports.
The initial and revised proof drafts differ in two local case splits in
[RuleCopies](../../../../rocq/AguaLPendingRuleCopies.v). The [check](compare.py)
removes proof bodies and requires identical remaining bytes, including
all statements. The [initial copy](initial/AguaLPendingRuleCopies.v.txt)
and plan are preserved. There are 48 additional worker queries
and [52 additional x64 queries](queries.json).

The proposed [bank update](../../../../rocq/AguaLPendingRuleBanks.v)
follows the invocation of `cons_block_recs_push` through eleven-word
descriptor copies, a nine-word header and publication. Nonempty
tables still require source descriptors from array 200 and vector
provenance. The vector witness supplies a matching site and preserved
cell values. Ordering that site in the same execution, handling
other publishers and maintaining the invariant through handoff
still require proof.

The [pin comparison](../../../../rocq/X64DriverNumericPins.v) extends
the numeric execution across the length guard and the comparison
of 21,375 bytes. Its success arm targets presize at step 375,322.
The short-input and mismatch results use the error path. Preserve
the same remaining choice stream and the possibility of an earlier
return. The later miss continuation still needs alignment.

Run `compare.py` from the repository root with the pinned Python.
If compiler errors require changes, preserve both this proposal and
the actual failure. Recheck every affected source hash and comparison.

Static work only. The projected 174 targets require new compiler
receipts and a separately registered full kernel profile.
`proof_acceptance=false`, `full_port_complete=false`.

## Source and instruction comparison

The [independent check](source_check.py) uses objdump on the pinned
byte literals in memory and reconstructs all 181 capacity groups.
It [matched](source-check.log) 39 call and pin instruction widths,
14 signed transfers, 186 guard branches, the skipped block and 55
AND instructions. It also checked both query lists and the four
unchanged entry premises. The success counts only apply under the
existing input and cut conditions. The short and mismatch cases
are local results. Reproduce with `python3 -B verification/cloud/evidence/agua-worker-pins-build-v1/source_check.py`
from the repository root. This gives no execution or kernel credit.

## Reviewing the combined reports

From the project root use the pinned Python with `-B` on
[test_pin_reports.py](test_pin_reports.py) and
[pin_reports.py](pin_reports.py) with `--preview`. The [negative
controls](report-tests.log) reject reassigned, duplicate, reordered
and changed names or manifests. After successful compilation and
origin verification, pass `--finish BUILD` to pin_reports.py. It
checks all 12 earlier commands against their original manifests
and checks the three additional report commands, including source
ranges and closed answers. Count 15 groups only after all pass.
