# Fuel joins in the next HOL replay

The [isolated Linux trial](build.tar.gz) passed SOURCE_FUEL_RUNS_THREE,
SOURCE_FUEL_RUNS_FOUR, SOURCE_WHNF_SORT_AT_TWO and SOURCE_FUEL_RUNS_FIVE
with the real worker definitions and supporting fuel facts. The original
four proofs required no edits. They allow the chained simulations to
combine multiple successful computations at a common fuel.

The [review](review.json) checked both command receipts against their
files, compared the regenerated proof script to the one executed and
verified the exact ordered theorem trace. The trial script ran for
22.92 seconds. Use
`python3 -B verification/cloud/diagnose_hol_knot_tail.py --case fuel --trace --execute`
to run a fresh trial. These checks do not extend the registered prefix.
The combined replay still needs all selected sources and registrations.
`full_port_complete=false`.
