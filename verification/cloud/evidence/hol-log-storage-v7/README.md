# Recover the failed row 603 runtime log

The [second replay](../hol-rows-568-715-v2/README.md) stopped during
initialization of Source_container_generated_history. Command 139 exited
2. Its 559,206,761-byte log remains in the [published archive](../hol-rows-568-715-v2/build.tar.zst.sha256).
The only eligible working file for generation 2 is

```
/workspace/.proof-native/hol-rows-568-715-v2/evidence/20261217T102841-e06dc75aa3134edfa21c07896c7a8eec/command.log
```

The [recovery tool](../../hol_irun_log_cold.py) defaults to the
[first failure](../hol-log-storage-v6/README.md) for compatibility.
Specify `--generation 2` before each action to use the distinct v7
manifest, second attempt, 6,653 inputs and reviewed digests. The tool
checks the target publication and raw Git blobs, final result and
receipt, driver wait status, terminal tool return, request, admission
and samples. It enumerates all 3,134 archive entries, checks all six
required evidence hashes, and compares every byte of the unpacked log
when present. All other files stay in place.

## Review and retirement

Run from the repository root with the original Linux user and group.
Both locks are advisory. Keep proof jobs, other storage operations
and historical readers idle throughout. Use the [synthetic tests](../../test_hol_irun_log_cold.py)
before planning. The tests include both generations, a temporary
roundtrip and rejection of a mixed manifest.

```sh
set -euo pipefail
set -C
d=verification/cloud/evidence/hol-log-storage-v7
tool=verification/cloud/hol_irun_log_cold.py
python3 -B verification/cloud/test_hol_irun_log_cold.py -v
python3 -B "$tool" --generation 2 plan > "$d/manifest.json"
sha256sum "$d/manifest.json" > "$d/manifest.json.sha256"
```

Review and publish the manifest, checksum, tool and tests before any
retirement. Set `p` to the independently reviewed manifest SHA-256.
Keep the checksum and all publications available for recovery.

```sh
python3 -B "$tool" --generation 2 verify --sha256 "$p"
python3 -B "$tool" --generation 2 retire --sha256 "$p"
```

Confirm `initially_present=true` and `change_bytes=559206761` before
applying. A repeat dry run should report zero eligible bytes.

```sh
python3 -B "$tool" --generation 2 retire --sha256 "$p" --apply
python3 -B "$tool" --generation 2 verify --sha256 "$p"
python3 -B "$tool" --generation 2 retire --sha256 "$p"
```

## Restore before historical review

Restore before inspecting the original working tree, repacking or
recovering from an interruption. Allow the full size, one inode and
normal filesystem headroom. The tool uses an unnamed file, full
readback and a no-replace link on Linux with O_TMPFILE and /proc/self/fd.
It checks the recovered log's bytes, read-only mode, owner, group and
nanosecond access and modification times, and restores the attempt
directory modification time. A subsequent reader may advance access
time. Inode number and change time may differ.

```sh
tool=verification/cloud/hol_irun_log_cold.py
python3 -B "$tool" --generation 2 restore --sha256 "$p"
python3 -B "$tool" --generation 2 restore --sha256 "$p" --apply
python3 -B "$tool" --generation 2 verify --sha256 "$p"
```

The second replay remains incomplete. This storage operation gives no
proof credit. `proof_acceptance=false`, `full_port_complete=false`.

## Reviewed manifest

Use `58f9d7dd507cb59e5845eb7b7270380f9869a484f06a52d287ebf1b9c62ca663` for `p`.
The [manifest](manifest.json) matches the second failure and all
3,134 archive entries. Only the duplicate runtime log is eligible.

The [application](retired.json) matched the [dry run](before.json).
The [archive verification](verify-after.json) and [repeat dry run](checked.json)
passed with no remaining changes. The published archive and all other
runtime files are unchanged.
