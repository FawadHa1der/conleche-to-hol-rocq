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

Leave `RESULT1128` and `REV1128` unset until the [history replay](../hol-rows-1002-1128-v2/README.md)
passes reconstruction and independent review. Set both real pins in the
driver and reviewer before the [monitored launch](../../hol_split_long_exit.py).
Require a new reconstruction and `review.py --version 3` on the actual
registry. `proof_acceptance=false` and `full_port_complete=false`.
