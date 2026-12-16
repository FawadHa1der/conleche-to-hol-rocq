# Storage for superseded HOL replay logs

The [utility](../../hol_log_cold.py) covers seven failed replays only.
It compares each unpacked command log byte for byte with its existing
Git archive, verifies the receipt, result and failure review, and pins
the file metadata for restoration. It rejects linked or altered files.
It never writes to a repository archive or a successful build.
It must operate outside active jobs on a quiescent workspace.

The [nine tests](tests.log) exercise temporary repositories, including
round trips, simulated interrupted operations, altered bytes, changed
receipts, absent Git blobs and links. The missing path diagnostic in
the Git test is intentional. No workspace logs were changed by these tests.
`full_port_complete=false`.

## Verified workspace storage

The [manifest](manifest.json) and [dry run](dry.json) were committed
before retiring seven expendable working copies. The [actual run](retired.json)
and [follow-up inspection](verified.json) verified the same archives
and their Git blobs, receipts and failure reviews. This frees
1,942,585,009 bytes of duplicate logs. Compare [before](space-before.log)
and [after](space-after.log) for disk availability. The original failed
commands stay failed. All successful builds and every tracked archive
are unchanged.

Before running an old failure review against one of these directories,
restore its log. With the seven original directories present and enough
space, run the following from the repository root while no job is active.

```sh
d=verification/cloud/evidence/hol-log-storage-v1
h=4c79c7ba280cfd2456cbd3cdb77f1ee7a659ad9a9a35c5115504b870aa63940a
sha256sum -c "$d/manifest.json.sha256"
python3 -B verification/cloud/hol_log_cold.py verify "$d/manifest.json" --sha256 "$h"
python3 -B verification/cloud/hol_log_cold.py restore "$d/manifest.json" --sha256 "$h" --apply
python3 -B verification/cloud/hol_log_cold.py verify "$d/manifest.json" --sha256 "$h"
```

Use `retire` in place of `restore` for the same checked storage
operation. Omit `--apply` for a dry run. Existing copies are verified
on either path. A fresh workspace may instead unpack the original
archives normally, including the complete logs.
