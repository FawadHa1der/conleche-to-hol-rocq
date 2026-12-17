# Source checks for the byte pipeline

The [driver](../../hol_knot_bytes_schedule.py) and [independent review](review.py)
agree on [23 fields](compare.log). The plan covers 29 sources,
213 exports, 62 ordinary declarations, six type witnesses and two
generated prelude equations in 12 commands. The observer also accounts
for 84 constants and 78 primitive definitions.

Check the [hoist binding](../../hol_knot_hoist_binding.py) and its inverse,
the definitions behind all three prepared projections and each entry
of the generated prelude. The [arithmetic support](../../hol_knot_bytes_arithmetic.ml)
must prove the needed facts in the kernel. All [12 driver tests](runner-tests.log)
and [11 independent tests](tests.log) passed with synthetic or source
inputs. These tests do not establish integrated theorem acceptance.

This version preserves the initial Scan predecessor template. Live
execution requires binding the reviewed Scan retry first.

`proof_acceptance=false`, `full_port_complete=false`.
