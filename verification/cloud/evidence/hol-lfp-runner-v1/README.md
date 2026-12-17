# HOL Light runner for the LFP source sequence

The [source preview](preview.json) covers rows 356 through 567 and
214 OCaml units. These comprise 212 unmodified sources and the two
audit units. The [runner](../../hol_knot_lfp.py) checks all five
earlier results through row 355 and the independent review before
staging. The [monitor](../../hol_lfp_exit.py) retains the pinned Linux
waitpid protocol. The [segment](../../hol_knot_lfp_segment.py) checks
the previous observations in lockstep and rechecks the two earlier
natural operation equations and reversible type mappings.

All [33 tests](tests.log) passed including the earlier operation
and segment fixtures. The [independent recipe](../hol-rows-356-567-v1/offline.json)
and [full predecessor preview](../hol-rows-356-567-v1/preview.json)
are available. The [file digests](checksums.log) pin these versions.

To reproduce the source preview, run
`python3 -B verification/cloud/hol_knot_lfp.py --last 567`.

No new proof is credited here. `proof_acceptance=false`,
`full_port_complete=false`.
