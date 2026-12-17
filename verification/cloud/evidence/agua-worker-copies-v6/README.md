# Recover superseded worker and store copies

The [manifest](../../retry-manifests/6f60399a0c8e05381e6db681c5cb67159ae4d16874b2ace0971af1bee47462ea.json)
selects worker rules v1–4 and store prefix v1–3. The [archive check](review.py)
and [size ledger](verified.json) cover 29,362 duplicate objects and 6,563
distinct digests. No selected path overlaps the archived compiler commands,
focused checks or current selections. The current incremental driver adds
a joint audit profile. The historical driver is pinned separately to the
version in each archive. Both [storage tests](tool-tests.log) and
[index tests](index-tests.log) use synthetic fixtures.

Retain all originals, direct command inputs and outputs, records,
archives and complete successor builds. Restore the entire group before
reproducing a historic working-tree snapshot, using a selected origin
directly, or archiving one again. This operation grants no proof credit.
`full_port_complete=false`.

## Generation 1

Four retained [worker](before-agua-worker-rule-histories-v1.log) and
[x64](before-x64-rom-check-a-prefix-v2.log) successor origin checks
matched their published records. The [save](save.log), independent
[member check](present.json) and [readback](verified.log) agree.
The [compressed index](index.json.gz) expands to SHA-256
`5e824ffb001be7ac277b3fbc1d19d16335844bd2f13998ac3b0e858c5d70e577`.
Keep the local compressed blobs and index in
`/workspace/.proof-native/recovery/reviewed-6f60399a0c8e05381e6db681c5cb67159ae4d16874b2ace0971af1bee47462ea-copies-v1`.
The Git index publication alone cannot replace the local blobs.

For full recovery, allow 2.4 GB and 30,000 inodes. Use both locks and
an idle proof window. Run these commands from the repository root.

```bash
set -euo pipefail
exec 8</workspace/.proof-linux/proof.lock
flock -n -x 8
exec 9</workspace/.proof-native
flock -n -x 9
m=6f60399a0c8e05381e6db681c5cb67159ae4d16874b2ace0971af1bee47462ea
i=5e824ffb001be7ac277b3fbc1d19d16335844bd2f13998ac3b0e858c5d70e577
python3 -B verification/cloud/rocq_startup_copies.py restore --manifest-sha256 "$m" --generation 1 --index-sha256 "$i"
PYTHONPATH=verification/cloud python3 -B verification/cloud/evidence/agua-worker-copies-v6/check_index.py "/workspace/.proof-native/recovery/reviewed-$m-copies-v1/index.json" "$i" --state present
```

## Result

[Compaction](compact.log) completed. The [independent index check](absent.json)
confirmed the exact retired names and the [second recovery readback](readback.log)
verified all stored digests. The four successor origin reviews still
matched their earlier publications. Free space rose from 7,151,984,640
to 9,070,125,056 bytes before the separate historical checkout change.
