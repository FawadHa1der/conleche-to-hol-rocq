# Leave enough time for the split replay

The last three checked HOL runtime commands through rows 355, 567 and
715 took 973, 1,262 and 1,413 seconds. The [failed decoder run](../hol-rows-716-1001-v2/README.md)
already needed 1,762 seconds before checking the full set of exports.
Each fresh process executes the entire earlier registry. The 2,400-second
runtime window leaves little margin for the 349 sources after row 1001
and for machine variation.

This [version](../../hol_knot_split_long.py) preserves all 114 commands,
using 3,600 seconds for the final runtime command only. The generation
budget stays at 7,200 seconds. Keep the 1 GiB RSS cap, 7 GiB reserve,
0.1-second sampling interval, input hashing, ordered command chain and
disk checks. The [independent reviewer](review.py) checks each policy
against this schedule. The old recipe and its reviewer still require
2,400 seconds.

The [two previews](compare.log) matched their [v2 counterparts](../hol-rows-1129-1350-v2/README.md)
byte for byte. There are 222 mathematical sources, 780 exports, 187
declarations, one datatype and three inductive relations. The [17 driver
tests](runner-tests.log) and [14 reviewer tests](tests.log) use fixtures.
The two receipt checks reject one another's runtime budget.

Leave `RESULT1128` and `REV1128` unset until the [history replay](../hol-rows-1002-1128-v3/README.md)
passes reconstruction and independent review. Set both real pins in the
driver and reviewer before the [monitored launch](../../hol_split_long_exit.py).
Require a new reconstruction and `review.py --version 3` on the actual
registry. `proof_acceptance=false` and `full_port_complete=false`.

## Regression with the complete inherited registry

The static preview used to omit the two IRUN controls from row 715.
The renderer temporarily used their names again and stopped with
`duplicate segment unit` before producing the renamed split controls.
The [regression](../../test_hol_knot_joined_registry.py) reproduces
the exception from the pinned row 715 archive and extends that roster
using both original source recipes. The revised driver requires both
original control names at their exact positions. It reserves those
names during temporary rendering only, checks the generated plan
against the full selector and checks the complete registry again.

The [three regression tests](../hol-rows-1351-1417-v1/registry-tests.log)
include absent, duplicated and reordered names. The [driver](runner-tests-registry.log)
and [independent](tests-registry.log) tests pass again. Both preview
files are byte-identical to the earlier proposal. Keep all actual
registry entries and historical controls for execution and review.

## Independent list types at row 1277

The two projection clauses of `SOURCE_INDEXED_SIMPLE_READ_CONGRUENCE`
quantify their argument lists separately. Their lengths suffice, so the
two element types need not agree. The split observer now uses the
[decoder's reversible type renaming](../../hol_decoder_fresh.py).
The [independent reviewer](split_terms.py) reconstructs the entire
typed congruence formula and checks both directions of substitution.
The [tests](tests-projection.log) also try merging the lists, changing
the order or arity of a renaming and substituting a different formula.

[Compare the previews](compare_projection.py) against the full-registry
proposals. The [comparison](compare-projection.log) shows only the
observer digest changed. All 25 proposed fields agree with the
independent preview. The [38 driver and registry tests](../hol-rows-1351-1417-v1/runner-tests-projection.log)
and 15 reviewer tests are offline checks. Both controls follow the
version 3 history retry. Its actual result and review are still required.

## History v3 accepted

The driver and reviewer now bind the observed [history result](../hol-rows-1002-1128-v3/driver-exit.json)
and [independent review](../hol-rows-1002-1128-v3/component-review.json).
The [runner](runner-static-bound.json) and [independent](offline-bound.json)
previews both match their earlier projections byte for byte. The joined
previews also match. All [38 shared tests](../hol-rows-1351-1417-v1/runner-tests-bound.log),
[15 split tests](tests-bound.log) and [six joined tests](../hol-rows-1351-1417-v1/tests-bound.log)
passed again. No new split exports have been accepted. The joined
tail still requires actual result and review digests from this run.
