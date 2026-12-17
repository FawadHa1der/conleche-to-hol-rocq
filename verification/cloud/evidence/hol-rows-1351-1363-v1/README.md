# Source checks for Scan and the frontend

The [driver](../../hol_knot_scan_schedule.py) and the [independent review](review.py)
agree on [21 fields](compare.log) for 13 sources, 82 exports,
208 declarations and 12 type witnesses. The 10 commands include a
complete replay. The expected registry change covers 9 types, 280
constants and 262 primitive definitions. All sources are unchanged.

The [27 driver tests](runner-tests.log) and [12 reviewer tests](tests.log)
check nested type construction, abbreviation snapshots, recursive
declarations, theorem closure and exact command inputs. Run previews
from the repository root. The first attempt from the cloud subdirectory
failed to resolve repository paths before emitting any data.

The [isolated diagnostic](../hol-rows-1351-1352-focus-v2/README.md) has
its own [typed review](checked-scan.json) of 134 declarations and five
closed exports. The [review script](check_scan_diagnostic.py) reads the
exact command log. The [receipt comparison](diagnostic-comparison.log)
binds the output to the archived execution. The trial has no registry
credit.

This source preview uses the original split schedule with endpoint
hashes unset. The live successor must bind the reviewed split retry
before execution. Keep the original control hashes for reproducibility.

`proof_acceptance=false`, `full_port_complete=false`.
