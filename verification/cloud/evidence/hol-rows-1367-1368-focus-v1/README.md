# Check prepared projections, prelude decoding and arithmetic

The [isolated trial](focus_bytes.py) selects 13 prerequisite type
declarations, the prepared type, three original projections, two
generated declarations and nine arithmetic goals. Its [five tests](tests.log)
and [monitored execution](verify-driver.log) passed. The [archive](verify-archive.log)
preserves all 24 members, with the exact commands and kernel snapshots.

The three projections have different quantifier orders. The observer
checks them individually. It checks the complete prelude equations and
the typed conclusions at all nine arithmetic sites. The selected part
of the registry added nine constants and seven definitions after the
prerequisite snapshot. No full program run is claimed.

The [integrated replay](../hol-rows-1364-1392-v2/README.md) remains pending.
`registry_credit=0`, `proof_acceptance=false`, `full_port_complete=false`.
