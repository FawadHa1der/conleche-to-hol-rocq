# Combined replay through the cache updates

[Attempt seven](build.tar.gz) used the sources at 1a1fcbd2e. The
[launch](launch-tool-return.json) and [driver](driver.log) show all
25 preparation commands passed. The [comparison](compare-prep.json)
with v6 shows identical ordered output names. Grouping reduced
preparation from 52 commands to 25, cumulative input entries from
144,299 to 69,183 and command time from 42.88 to 27.93 seconds.
Sources and compiler options control grouping. This comparison
does not assume byte equality for changed sources.

The runtime passed the earlier failure in Source_fuel_run_composition
and loaded through Source_cached_memo_updates. Its row 89 search in
Source_cached_memo_wrappers reached 3,935,449 inferences. The log
does not identify the precise tactic. The [manual stop](manual-stop.json)
matched the child PID, parent, start time, command, working directory,
sample and search output before sending SIGTERM only to that child.
The runner recorded exit −15 after 635.03 seconds. The driver
[returned](terminal-tool-return.json) exit 1. The [review](failed-review.json)
reconstructed the inputs, outputs and receipts of all 26 commands
and verified the stop, log hash and preceding 31,626-row prefix.

Check the archive SHA-256 sidecar and run `python3 -B verification/cloud/evidence/hol-linux-knot-65-110-v7/compare-prep.py`
from the repository root with the original builds. At the run's
source revision, repeat the receipt review from this directory with
`python3 -B review_failed.py | cmp - failed-review.json`.

No new registration credit. The accepted prefix remains 405.
`full_port_complete=false`.
