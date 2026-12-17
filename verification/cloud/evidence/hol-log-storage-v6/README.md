# Recover the failed row 568 runtime log

The [failed command](../hol-rows-568-715-v1/README.md) exited 2 during
initialization of Source_fueled_run. Its 558,177,934-byte log remains
in the published [archive](../hol-rows-568-715-v1/build.tar.zst.sha256)
from commit `dd8faa91d`. The only eligible working copy is

```
/workspace/.proof-native/hol-rows-568-715-v1/evidence/20261217T092931-9f28502c28bf4847b19371ffc80d801d/command.log
```

The [tool](../../hol_irun_log_cold.py) checks exact SHA-256 values for
the local Zstandard archive and its Git blob, sidecar, published failure
reviews, launch records, driver exit, surviving result, final receipt,
request, admission and samples. It streams through all 3,134 archive entries
with `/usr/bin/zstd -qdc`, matches the six relevant members, and compares
the log against the unpacked copy byte for byte when present. It rejects
unsafe paths, links, unexpected metadata, changed runtime directories,
changed manifests and busy proof locks. The archive, earlier logs, receipts,
samples and runtime inputs remain in place. All original [recovery
helpers](../../hol_log_cold.py) are unchanged.

Use the repository root on Linux. Keep the original user and group.
Keep proof jobs, archive work and historical inspections idle throughout,
including between supervised commands. The locks are advisory. The
[nine tests](../../test_hol_irun_log_cold.py) use synthetic records and
streams. A temporary directory tests Linux restore, including rejection of
a corrupt readback and refusal to overwrite an existing log. The tests do
not touch live evidence or require a proof launch.

## Plan and dry run

Run the plan once with shell overwrite protection. Inspect its output and
publish the manifest and digest along with the tool and tests. The later
commands require a matching Git blob at HEAD. Record the reviewed digest
independently for recovery.

```sh
set -euo pipefail
set -C
d=verification/cloud/evidence/hol-log-storage-v6
tool=verification/cloud/hol_irun_log_cold.py
python3 -B verification/cloud/test_hol_irun_log_cold.py -v
python3 -B "$tool" plan > "$d/manifest.json"
sha256sum "$d/manifest.json" > "$d/manifest.json.sha256"
```

After publication, set `p` to the independently reviewed manifest SHA-256.
Expect `initially_present=true` and `change_bytes=558177934` on the
first retirement dry run. Actual space recovered depends on the filesystem.

```sh
python3 -B "$tool" verify --sha256 "$p"
python3 -B "$tool" retire --sha256 "$p"
```

Only after reviewing the dry run, the following commands retire the
duplicate and verify the postcondition. A second retirement dry run
should report zero eligible bytes.

```sh
python3 -B "$tool" retire --sha256 "$p" --apply
python3 -B "$tool" verify --sha256 "$p"
python3 -B "$tool" retire --sha256 "$p"
```

## Restore before historical review

Restore before checking the original failed command or repacking its tree.
Restore first after any interrupted update. Allow at least the log size
and one inode plus normal filesystem headroom. Restoration uses a same-
directory unnamed file, full readback, a no-replace hard link, and a
directory sync. Linux must support O_TMPFILE and /proc/self/fd. The tool
restores the recorded file bytes, read-only mode, owner, group, atime and
mtime in nanoseconds. A later reader may advance atime. It restores the
attempt directory mtime. Inode numbers and ctime may change.

```sh
tool=verification/cloud/hol_irun_log_cold.py
python3 -B "$tool" restore --sha256 "$p"
python3 -B "$tool" restore --sha256 "$p" --apply
python3 -B "$tool" verify --sha256 "$p"
```

The original replay remains failed. This procedure grants zero proof
credit. `proof_acceptance=false` and `full_port_complete=false`.

The [original eight cases](tests.log) and [expanded suite](tests-restore.log)
passed. The expanded suite includes the temporary restore exercise.

The published [manifest](manifest.json) has SHA-256
`2da999d9ed94b8501550d882ea51ee938342693a6dcdeb7f34059eaa6871477f`.
All 3,134 archive entries were enumerated. The archived log matched
the surviving 558,177,934 bytes. Use this digest for recovery.

The [dry run](before.json) and [application](retired.json) matched.
The [second comparison](verify-after.json) verified the archive
against the retained evidence and the [repeat dry run](checked.json)
reported zero further bytes. Restore before inspecting the original
raw working tree. The published archive remains intact.
