# Schedule the installer histories after their definitions

The [previous failure](../hol-rows-568-715-v2/README.md) exposed HOL
constants that ML imports do not capture. The [dependency scan](dependency-order.json)
checks the 561 original sources in rows 568 through 1128. Rows 603 and
612 quote nine later constants, the last of which is defined in 1128.
Rows 604 and 606 depend on those histories. Keep all four pending in
the order 603, 604, 606, 612 immediately after 1128.

The [scheduled driver](../../hol_knot_irun_schedule.py) selects 144
of the 148 sources, with 447 exports and 42 declaration bodies. It
reproduces the complete selection before filtering, retains all 353
input pins and the original catalogue IDs, and records the pending
IDs in the plan. Only the internal observer uses dense positions for
registration order. The relation remains first. The three bounded
proof changes at row 568 are the same as in the previous attempt.
No other staged mathematical file changes.

The [independent reviewer](review.py) reconstructs all selected
bindings from the original catalogue, verifies the semantic order
and checks the scheduled inventory. The [32 controller tests](runner-tests.log)
and [six reviewer tests](tests.log) passed. The two source previews
match on [24 fields](compare.log). The [new launch](launch-tool-return.json)
uses the same six predecessors, interpreter and monitored serial
policy. All previous initializers run again. Use the driver with
the same build and predecessor arguments and `--check` after success.
Save checked-replay.json before `python3 -B review.py --last 715 --version 3`.

This selection can extend contiguous coverage only through 602.
The existing decoder preflight targets a complete contiguous predecessor
and cannot consume this schedule. A scheduled successor must verify
the exact pending IDs and reclaim them after 1128. Keep all evidence
and give no new source credit before successful replay, reconstruction
and independent review.

`proof_acceptance=false`, `full_port_complete=false`.

## Runtime admission

The [prefix check](inspect-start.log) verified the 138 completed
receipts, outputs, next input maps, plan and preview. The runtime
[request](request.gz) has 6,643 inputs. The [admission](admission.gz)
and [driver prefix](driver-prefix.gz) are preserved independently
of the eventual runtime outcome. No proof credit at admission.

## Completed scheduled run

[All 139 commands](driver.log) passed, including the 1,412.743-second
runtime. The [terminal status](verify-driver.log) matches the launch
and driver result. The [runtime evidence](inspect-run.log) matches
the original request, admission, driver prefix and 6,643 inputs.
This run loaded 1,165 units including all earlier initializers.
The [verified archive](verify-archive.log) preserves all 3,124 entries
of the working build. Preserve both earlier failures separately.

The successful command alone gives no new source credit. Require
independent reconstruction and review before updating coverage.

## Reviewed result

[Reconstruction](checked-replay.json) reproduced the audit. The
[independent review](component-review.json) verified 447 closed exports,
42 declaration bodies and the least relation source_fueledRun with its
rules, induction and cases theorems. The registration delta contains
43 constants and 43 basic definitions. The same three axioms, 34
rewrites and three abbreviations remain. Binding comparisons account
for nine exports and four declarations up to alpha equivalence. No
theorem statement changed.

This adds 144 sources to the previous 908. The first 943 mathematical
sources are contiguous through catalogue row 602. Another 109 were
checked after that gap. The total is 1,052 of 1,758, leaving 706.
The [scheduled decoder](../hol-rows-716-1001-v2/README.md) preserves
all four outstanding IDs. The [history segment](../hol-rows-1002-1128-v1/README.md)
must restore them after row 1128.

`component_replay_accepted=true`, `proof_acceptance=false`,
`full_port_complete=false`.
