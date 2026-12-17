# Duplicate metadata recovery for generation 2

The [published plan](plan.json) covers 78,106 reuse records and
summaries across 27 closed builds. Its SHA-256 is
`5fe8596de719120aa58ed7551325e22c1b2dcb95ee8c01ac3805ba07e734b6e3`.

The [trial](trial-retire.json) and [recovery](trial-restore.json)
matched 461 records and 3,272,657 logical bytes. The
[following preview](trial-checked.json) found no missing files or
pending directory repairs. The [full pass](retired.json) matched
the [dry run](before.json) for 380,691,786 logical bytes.
The [post-check](checked.json) had no remaining changes.
The [recovery preview](restore-preview.json) matched the entire
selection. Measured free space grew by 536,367,104 bytes between
the two filesystem snapshots. The [origin checks](origins-after.log)
matched the [trial checks](origins-trial.log) and their original
published logs. All original compiler commands and outputs remain.

Use the [recovery procedure](../rocq-reuse-review-v1/README.md)
with generation 2 and the above digest. Restore these files before
the [staged sources](../rocq-staged-sources-v2/README.md), earlier
object recovery, historical review or direct reuse of a selected build.
Keep the archived publications available. This changes storage only.
`proof_acceptance=false`, `full_port_complete=false`.
