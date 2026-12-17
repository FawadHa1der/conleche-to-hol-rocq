# Recovery index for three failed compiler diagnostics

The [selection](save.log) covers 5,176 redundant object copies from
main-stop-race-v2, main-stop-install-drain-v1 and agua-pending-verdict-v5.
It omits every command input, expected output and new compile. Each
of the three original committed archives was verified. The [index](index.json.gz)
preserves names, hashes, modes and timestamps. The 3,572 unique objects
are compressed in the private recovery store. The [check](verified.log)
verified this store before any compaction. All [30 tests](tests.log)
passed, including restoration on a private fixture.

Drain directly uses Race. Restore this group before using these three
failed builds as direct origins or checking their full historical working
trees on this machine. Run from the repository root outside proof jobs.

```sh
python3 -B verification/cloud/rocq_startup_copies.py restore \
  --batch main-closed --index-sha256 5b087e78c41c12bd367db0d03944cdbbb7d7427aa075e0617e90206f507ca8f9
```

The successful builds and compiler receipt inputs remain live.
This storage operation grants no proof credit. `full_port_complete=false`.

The [applied operation](compact-launch.json) verified the same index
and compacted all 5,176 copies. [Free space](space-after.log) includes
the separate [HOL log operation](../hol-log-storage-v4/README.md).
Live restoration has not been needed.
