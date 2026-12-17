# Idle project read cache

The fourth [worker request](../agua-worker-first-miss-build-v4/README.md)
reached admission with 11,668,545,536 bytes available against an 11 GiB
threshold. This checkout has a 32 GiB cgroup limit. The Linux accounting
includes resident file pages, even though the host can reclaim them.
The runner still uses the full measured usage and its original limits.

The [helper](../../release_proof_read_cache.py) takes the proof lock and
a lock on the native build directory. Between jobs only, it asks Linux
to release cached reads of regular files owned by this user under
verification and the repository object store. It skips links and checks
the opened file before and after the advice. It never writes those files
or asks for a system-wide cache drop. Keep all proof, storage and Git
jobs idle. The optional `--include-native` also visits the private
builds and proof tools. Prefer the default to keep frequently used
compiler inputs resident.

Run the pinned Python with `-B verification/cloud/release_proof_read_cache.py`
and capture the JSON separately. Check measured headroom again before
launch. The [first observation](first.json) recorded a change in cgroup
usage from 18,032,283,648 to 13,776,281,600 bytes and 20,583,456,768
bytes of headroom at the next measurement. This observation does not
guarantee any later admission. See [tests](tests.log).

`proof_acceptance=false`, `full_port_complete=false`.
